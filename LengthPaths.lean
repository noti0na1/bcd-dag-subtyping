import BCD
namespace BCD
namespace LengthPaths

/-- One-atom atomic-domain syntax, with arbitrary nesting in codomains. -/
inductive Shape where
  | atom
  | top
  | meet : Shape → Shape → Shape
  | step : Shape → Shape
deriving Repr, DecidableEq

def denote : Shape → Ty
  | .atom => .atom 0
  | .top => .top
  | .meet a b => .meet (denote a) (denote b)
  | .step a => .arr (.atom 0) (denote a)

def lengths : Shape → List Nat
  | .atom => [0]
  | .top => []
  | .meet a b => lengths a ++ lengths b
  | .step a => (lengths a).map Nat.succ

def word (k : Nat) : Path := ⟨List.replicate k (.atom 0),0⟩

theorem paths_eq (s : Shape) : paths (denote s) = (lengths s).map word := by
  induction s with
  | atom => rfl
  | top => rfl
  | meet a b ha hb => simp [denote,lengths,paths,ha,hb,List.map_append]
  | step a ha => simp only [denote,lengths,paths,ha,List.map_map]; rfl

theorem domains_length {a b : List Ty} (h : DomainsLE a b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem word_match (i j : Nat) : PathLE (word i) (word j) ↔ i = j := by
  constructor
  · intro h
    have he := domains_length h.1
    simpa [word] using he
  · intro h
    subst j
    exact PathLE.refl _

theorem sub_iff_lengths (s t : Shape) :
    Sub (denote s) (denote t) ↔ ∀ k ∈ lengths t, k ∈ lengths s := by
  rw [sub_iff_covers]
  unfold Covers
  rw [paths_eq,paths_eq]
  constructor
  · intro h k hk
    obtain ⟨p,hp,hm⟩ := h (word k) (List.mem_map.mpr ⟨k,hk,rfl⟩)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have he := (word_match j k).mp hm
    rwa [he] at hj
  · intro h q hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
    exact ⟨word k,List.mem_map.mpr ⟨k,h k hk,rfl⟩,PathLE.refl _⟩

def prependSteps (k : Nat) (s : Shape) : Shape :=
  match k with
  | 0 => s
  | k+1 => .step (prependSteps k s)

theorem prefix_lengths (k : Nat) (s : Shape) :
    lengths (prependSteps k s) = (lengths s).map (fun i => k+i) := by
  induction k with
  | zero => simp [prependSteps]
  | succ k ih => simp [prependSteps,lengths,ih,List.map_map,Function.comp_def,Nat.succ_add]

/-- A line of N constructor vertices with a marked meet at rank r has
    precisely two length outcomes: the prependSteps and the full spine minus one. -/
def markedLine (N r : Nat) : Shape :=
  prependSteps r (.meet .atom (prependSteps (N-r-1) .atom))

theorem marked_lengths (N r : Nat) (hr : r < N) :
    lengths (markedLine N r) = [r,N-1] := by
  unfold markedLine
  rw [prefix_lengths]
  simp [lengths,prefix_lengths]
  omega

def join (ss : List Shape) (seed : Shape) : Shape :=
  ss.foldr Shape.meet seed

theorem join_lengths (ss : List Shape) (seed : Shape) :
    lengths (join ss seed) = ss.flatMap lengths ++ lengths seed := by
  induction ss with
  | nil => rfl
  | cons a as ih =>
    change lengths (.meet a (join as seed)) = _
    simp [lengths,ih,List.append_assoc]

/-- Source of the one-atom order test. Each copy of the marked line is
    shifted by a positive offset, with one fixed full-length chain. -/
def orderSource (N t : Nat) : Shape :=
  join ((List.range (N-1)).map (fun j => prependSteps (j+1) (markedLine N t)))
    (prependSteps (N-1) .atom)

theorem orderSource_mem (N t r : Nat) (ht : t < N) :
    r ∈ lengths (orderSource N t) ↔
      r = N-1 ∨ ∃ j : Nat, j < N-1 ∧
        (r = j+1+t ∨ r = j+1+(N-1)) := by
  unfold orderSource
  rw [join_lengths,List.mem_append,List.mem_flatMap,prefix_lengths]
  simp only [lengths,List.map_cons,List.map_nil,List.mem_singleton]
  constructor
  · rintro (⟨s,hs,hm⟩ | h)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
      rw [prefix_lengths,marked_lengths N t ht] at hm
      have hj' := List.mem_range.mp hj
      simp at hm
      exact Or.inr ⟨j,hj',hm⟩
    · exact Or.inl (by simpa using h)
  · rintro (h | ⟨j,hj,hm⟩)
    · right
      simpa using h
    · left
      refine ⟨prependSteps (j+1) (markedLine N t),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
      rw [prefix_lengths,marked_lengths N t ht]
      simpa using hm

/-- The semantic core of the line-order reduction. Encoding an arbitrary
    pointer line with the marked constructors does not require computing
    either rank; those ranks appear only in this correctness statement. -/
theorem order_reduction (N t s : Nat) (ht : t < N) (hs : s < N) (hne : s ≠ t) :
    Sub (denote (orderSource N t)) (denote (markedLine N s)) ↔ t < s := by
  rw [sub_iff_lengths,marked_lengths N s hs]
  constructor
  · intro h
    have hh := (orderSource_mem N t s ht).mp (h s (by simp))
    rcases hh with he | ⟨j,hj,he | he⟩ <;> omega
  · intro h r hr
    simp at hr
    apply (orderSource_mem N t r ht).mpr
    rcases hr with rfl | rfl
    · exact Or.inr ⟨r-t-1,by omega,Or.inl (by omega)⟩
    · exact Or.inl rfl

#print axioms sub_iff_lengths
#print axioms marked_lengths
#print axioms order_reduction
end LengthPaths
end BCD
