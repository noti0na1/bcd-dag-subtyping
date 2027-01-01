import BCD

/-!
# Optimizing negative BCD certificates

The following results use the same negative-table semantics as `BCD.checkTable`.
A row is a pair of graph-node indices.  We first relate the propositional
negative-table specification to the Boolean checker for arbitrary selected
row sets, then characterize the row budgets of two reduction shapes.
-/

namespace BCD.Certificates

abbrev Row (n : Nat) := Fin n × Fin n

/-- A row list represents a set: duplicates have no semantic effect, and only
increase the list length used as a budget. -/
def Selected (rows : List (Row n)) (s t : Fin n) : Prop := (s,t) ∈ rows

def word (ds : List (Fin n)) : GPath n := ⟨ds, 0⟩

theorem word_match_one (R : Fin n → Fin n → Prop) (a b : Fin n) :
    (word [a]).matches R (word [b]) ↔ R b a := by
  constructor
  · intro h
    cases h.1 with
    | cons h₀ _ => exact h₀
  · intro h
    exact ⟨.cons h .nil, rfl⟩

theorem word_match_two (R : Fin n → Fin n → Prop) (a a' b b' : Fin n) :
    (word [a,a']).matches R (word [b,b']) ↔ R b a ∧ R b' a' := by
  constructor
  · intro h
    cases h.1 with
    | cons h₀ h₁ =>
      cases h₁ with
      | cons h₁ _ => exact ⟨h₀,h₁⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨.cons h₀ (.cons h₁ .nil), rfl⟩

theorem word_no_match_empty_one (R : Fin n → Fin n → Prop) (a : Fin n) :
    ¬ (word []).matches R (word [a]) := by
  intro h
  cases h.1

theorem word_no_match_one_empty (R : Fin n → Fin n → Prop) (a : Fin n) :
    ¬ (word [a]).matches R (word []) := by
  intro h
  cases h.1

/-- Existence of a checked table with exactly the designated flags is
equivalent to the original negative-table specification. -/
theorem checked_flags_iff (g : DAG n) (R : Fin n → Fin n → Prop) :
    (∃ c : Table n, checkTable g c = true ∧
      ∀ s t, c.flag s t = true ↔ R s t) ↔ ValidNeg g R := by
  classical
  constructor
  · rintro ⟨c,hc,hflag⟩ s t hr
    have hf := (hflag s t).mpr hr
    cases h : c s t with
    | none => simp [Table.flag, h] at hf
    | some q =>
      obtain ⟨hq,hn⟩ := (checkEntry_some g c s t h).mp ((checkTable_iff g c).mp hc s t)
      refine ⟨q,hq,?_⟩
      intro p hp hm
      apply hn p hp
      refine ⟨hm.1.monoOn ?_,hm.2⟩
      intro a _ b _ hnr
      cases he : c.flag b a with
      | false => rfl
      | true => exact False.elim (hnr ((hflag b a).mp he))
  · intro valid
    let c : Table n := fun s t => if h : R s t then some (Classical.choose (valid s t h)) else none
    have hflag : ∀ s t, c.flag s t = true ↔ R s t := by
      intro s t
      by_cases h : R s t <;> simp [c,Table.flag,h]
    refine ⟨c,(checkTable_iff g c).mpr ?_,hflag⟩
    intro s t
    by_cases h : R s t
    · have he : c s t = some (Classical.choose (valid s t h)) := by simp [c,h]
      apply (checkEntry_some g c s t he).mpr
      obtain ⟨hq,hn⟩ := Classical.choose_spec (valid s t h)
      refine ⟨hq,?_⟩
      intro p hp hm
      apply hn p hp
      refine ⟨hm.1.monoOn ?_,hm.2⟩
      intro a _ b _ hf hr
      have hh := (hflag b a).mpr hr
      simp_all
    · simp [checkEntry,c,h]

/-- Incidence lists are indexed by elements. -/
def CoversSets (inc : Fin r → List (Fin m)) (chosen : List (Fin m)) : Prop :=
  ∀ e, ∃ i ∈ inc e, i ∈ chosen

/-- The path equations used by the atomic-codomain Set Cover reduction.
All paths in the reduction have at most one arrow.  The actual graph-node
identities are retained, rather than quotienting paths by unfolded types. -/
structure SetCoverShape (g : DAG n) (m r : Nat) where
  p : Fin n
  q : Fin n
  s : Fin n
  t : Fin n
  G : Fin m → Fin n
  D : Fin r → Fin n
  inc : Fin r → List (Fin m)
  prev : Fin m → Fin n
  pPaths : g.paths p = [word []]
  qPaths : g.paths q = [word [p]]
  tPaths : g.paths t = [word [q]]
  sPaths : ∀ w, w ∈ g.paths s ↔ ∃ e : Fin r, w = word [D e]
  dPaths : ∀ e w, w ∈ g.paths (D e) ↔ ∃ i ∈ inc e, w = word [G i]
  gPaths : ∀ i, g.paths (G i) = [word [prev i]]
  Ginj : ∀ ⦃i j⦄, G i = G j → i = j
  Dinj : ∀ ⦃e f⦄, D e = D f → e = f
  root_set : ∀ i, (s,t) ≠ (G i,p)
  root_elem : ∀ e, (s,t) ≠ (q,D e)
  elem_set : ∀ e i, (q,D e) ≠ (G i,p)

namespace SetCoverShape
variable {n m r : Nat} {g : DAG n}

def rows (sh : SetCoverShape g m r) (chosen : List (Fin m)) : List (Row n) :=
  (sh.s,sh.t) :: ((List.finRange r).map (fun e => (sh.q,sh.D e)) ++
    chosen.map (fun i => (sh.G i,sh.p)))

theorem mem_rows (sh : SetCoverShape g m r) (chosen : List (Fin m)) (u v : Fin n) :
    Selected (sh.rows chosen) u v ↔
    (u,v) = (sh.s,sh.t) ∨ (∃ e, (u,v) = (sh.q,sh.D e)) ∨
      ∃ i ∈ chosen, (u,v) = (sh.G i,sh.p) := by
  simp only [Selected,rows,List.mem_cons,List.mem_append,List.mem_map]
  constructor
  · rintro (h | ⟨e,_,h⟩ | ⟨i,hi,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e,h.symm⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h.symm⟩)
  · rintro (h | ⟨e,h⟩ | ⟨i,hi,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e,List.mem_finRange e,h.symm⟩)
    · exact Or.inr (Or.inr ⟨i,hi,h.symm⟩)

theorem rows_length (sh : SetCoverShape g m r) (chosen : List (Fin m)) :
    (sh.rows chosen).length = 1 + r + chosen.length := by
  simp [rows]
  omega

theorem rows_nodup (sh : SetCoverShape g m r) (chosen : List (Fin m))
    (nd : chosen.Nodup) : (sh.rows chosen).Nodup := by
  unfold rows
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e,_,he⟩ := List.mem_map.mp h
      exact sh.root_elem e he.symm
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
      exact sh.root_set i hi.symm
  · apply List.Pairwise.map _ _ (List.nodup_finRange r)
    intro e f hn he
    exact hn (sh.Dinj (congrArg Prod.snd he))
  · apply List.Pairwise.map _ _ nd
    intro i j hn hi
    exact hn (sh.Ginj (congrArg Prod.fst hi))
  · intro a ha b hb e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact sh.elem_set x y e

/-- Every valid root certificate must include every element row; one
chosen target witness for that row forces a set row covering the element. -/
theorem root_forces (sh : SetCoverShape g m r) (R : Fin n → Fin n → Prop)
    (valid : ValidNeg g R) (root : R sh.s sh.t) :
    ∀ e, R sh.q (sh.D e) ∧ ∃ i ∈ sh.inc e, R (sh.G i) sh.p := by
  classical
  obtain ⟨w,hw,hno⟩ := valid sh.s sh.t root
  have heq : w = word [sh.q] := by simpa [sh.tPaths] using hw
  subst w
  intro e
  have hreq : R sh.q (sh.D e) := by
    apply Classical.byContradiction
    intro h
    exact hno _ ((sh.sPaths _).mpr ⟨e,rfl⟩)
      ((word_match_one _ _ _).mpr h)
  obtain ⟨w,hw,hno⟩ := valid sh.q (sh.D e) hreq
  obtain ⟨i,hi,rfl⟩ := (sh.dPaths _ _).mp hw
  refine ⟨hreq,i,hi,?_⟩
  apply Classical.byContradiction
  intro h
  exact hno _ (by simp [sh.qPaths]) ((word_match_one _ _ _).mpr h)

/-- A cover gives an actual negative table with precisely its set rows,
all element rows, and the root. -/
theorem rows_valid (sh : SetCoverShape g m r) (chosen : List (Fin m))
    (cover : CoversSets sh.inc chosen) : ValidNeg g (Selected (sh.rows chosen)) := by
  classical
  intro u v huv
  rcases (sh.mem_rows chosen u v).mp huv with h | ⟨e,h⟩ | ⟨i,hi,h⟩
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hu hv
    subst u; subst v
    refine ⟨word [sh.q],by simp [sh.tPaths],?_⟩
    intro w hw hm
    obtain ⟨e,rfl⟩ := (sh.sPaths _).mp hw
    exact (word_match_one _ _ _).mp hm ((sh.mem_rows _ _ _).mpr (Or.inr (Or.inl ⟨e,rfl⟩)))
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hu hv
    subst u; subst v
    obtain ⟨i,hi,hch⟩ := cover e
    refine ⟨word [sh.G i],(sh.dPaths _ _).mpr ⟨i,hi,rfl⟩,?_⟩
    intro w hw hm
    have h : w = word [sh.p] := by simpa [sh.qPaths] using hw
    subst w
    exact (word_match_one _ _ _).mp hm
      ((sh.mem_rows _ _ _).mpr (Or.inr (Or.inr ⟨i,hch,rfl⟩)))
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hu hv
    subst u; subst v
    refine ⟨word [],by simp [sh.pPaths],?_⟩
    intro w hw hm
    have h : w = word [sh.prev i] := by simpa [sh.gPaths] using hw
    subst w
    exact word_no_match_one_empty _ _ hm

/-- Exact row-budget reduction to Set Cover on this graph shape.
The result also holds for duplicate-bearing row lists, which cannot improve
the optimum.  The graph hypotheses are precisely the path equations and
distinct mandatory row identities of the reduction. -/
theorem budget_iff (sh : SetCoverShape g m r) (k : Nat) :
    (∃ rs : List (Row n), rs.length ≤ 1+r+k ∧
      Selected rs sh.s sh.t ∧ ValidNeg g (Selected rs)) ↔
    ∃ chosen : List (Fin m), chosen.length ≤ k ∧ CoversSets sh.inc chosen := by
  classical
  constructor
  · rintro ⟨rs,hlen,hroot,valid⟩
    let chosen := (List.finRange m).filter (fun i => decide (Selected rs (sh.G i) sh.p))
    have hmem : ∀ i, i ∈ chosen ↔ Selected rs (sh.G i) sh.p := by
      intro i
      simp [chosen,List.mem_finRange]
    have nd : chosen.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have forced := sh.root_forces (Selected rs) valid hroot
    have hsub : sh.rows chosen ⊆ rs := by
      intro a ha
      rcases a with ⟨u,v⟩
      rcases (sh.mem_rows chosen u v).mp ha with h | ⟨e,h⟩ | ⟨i,hi,h⟩
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        simp only at hu hv
        subst u; subst v; exact hroot
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        simp only at hu hv
        subst u; subst v; exact (forced e).1
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        simp only at hu hv
        subst u; subst v; exact (hmem i).mp hi
    have hle := (sh.rows_nodup chosen nd).length_le_of_subset hsub
    rw [sh.rows_length] at hle
    refine ⟨chosen,by omega,?_⟩
    intro e
    obtain ⟨i,hi,hr⟩ := (forced e).2
    exact ⟨i,hi,(hmem i).mpr hr⟩
  · rintro ⟨ch,hch,hcover⟩
    refine ⟨sh.rows ch,?_,(sh.mem_rows _ _ _).mpr (Or.inl rfl),sh.rows_valid ch hcover⟩
    rw [sh.rows_length]
    omega

theorem checked_budget_iff (sh : SetCoverShape g m r) (k : Nat) :
    (∃ rs : List (Row n), rs.length ≤ 1+r+k ∧
      Selected rs sh.s sh.t ∧ ∃ c : Table n, checkTable g c = true ∧
        ∀ u v, c.flag u v = true ↔ Selected rs u v) ↔
    ∃ chosen : List (Fin m), chosen.length ≤ k ∧ CoversSets sh.inc chosen := by
  simp only [checked_flags_iff]
  exact sh.budget_iff k

end SetCoverShape

#print axioms checked_flags_iff
#print axioms SetCoverShape.checked_budget_iff


/-- A Vertex Cover instance as an explicit list of edges. -/
def CoversEdges (edges : List (Fin m × Fin m)) (chosen : List (Fin m)) : Prop :=
  ∀ e ∈ edges, e.1 ∈ chosen ∨ e.2 ∈ chosen

/-- The fixed-witness reduction has root paths of length two and all
selected set rows have exactly one target path. -/
structure VertexCoverShape (g : DAG n) (m : Nat) where
  p : Fin n
  s : Fin n
  t : Fin n
  G : Fin m → Fin n
  prev : Fin m → Fin n
  edges : List (Fin m × Fin m)
  pPaths : g.paths p = [word []]
  tPaths : g.paths t = [word [p,p]]
  sPaths : ∀ w, w ∈ g.paths s ↔ ∃ e ∈ edges, w = word [G e.1,G e.2]
  gPaths : ∀ i, g.paths (G i) = [word [prev i]]
  Ginj : ∀ ⦃i j⦄, G i = G j → i = j
  root_set : ∀ i, (s,t) ≠ (p,G i)

namespace VertexCoverShape

variable {n m : Nat} {g : DAG n}

def rows (sh : VertexCoverShape g m) (chosen : List (Fin m)) : List (Row n) :=
  (sh.s,sh.t) :: chosen.map (fun i => (sh.p,sh.G i))

theorem mem_rows (sh : VertexCoverShape g m) (chosen : List (Fin m)) (u v : Fin n) :
    Selected (sh.rows chosen) u v ↔
    (u,v) = (sh.s,sh.t) ∨ ∃ i ∈ chosen, (u,v) = (sh.p,sh.G i) := by
  simp only [Selected,rows,List.mem_cons,List.mem_map]
  constructor
  · rintro (h | ⟨i,hi,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,h.symm⟩
  · rintro (h | ⟨i,hi,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,h.symm⟩

theorem rows_length (sh : VertexCoverShape g m) (ch : List (Fin m)) :
    (sh.rows ch).length = 1+ch.length := by
  simp [rows]; omega

theorem rows_nodup (sh : VertexCoverShape g m) (ch : List (Fin m))
    (nd : ch.Nodup) : (sh.rows ch).Nodup := by
  rw [rows,List.nodup_cons]
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact sh.root_set i hi.symm
  · apply List.Pairwise.map _ _ nd
    intro i j hn h
    exact hn (sh.Ginj (congrArg Prod.snd h))

theorem root_forces (sh : VertexCoverShape g m) (R : Fin n → Fin n → Prop)
    (valid : ValidNeg g R) (root : R sh.s sh.t) :
    ∀ e ∈ sh.edges, R sh.p (sh.G e.1) ∨ R sh.p (sh.G e.2) := by
  classical
  obtain ⟨w,hw,hn⟩ := valid sh.s sh.t root
  have he : w = word [sh.p,sh.p] := by simpa [sh.tPaths] using hw
  subst w
  intro e he
  have h := hn (word [sh.G e.1,sh.G e.2]) ((sh.sPaths _).mpr ⟨e,he,rfl⟩)
  apply Classical.byContradiction
  intro hr
  apply h
  exact (word_match_two _ _ _ _ _).mpr
    ⟨fun a => hr (Or.inl a), fun b => hr (Or.inr b)⟩

theorem rows_valid (sh : VertexCoverShape g m) (ch : List (Fin m))
    (cover : CoversEdges sh.edges ch) : ValidNeg g (Selected (sh.rows ch)) := by
  intro u v h
  rcases (sh.mem_rows ch u v).mp h with h | ⟨i,hi,h⟩
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hu hv
    subst u; subst v
    refine ⟨word [sh.p,sh.p],by simp [sh.tPaths],?_⟩
    intro w hw hm
    obtain ⟨e,he,rfl⟩ := (sh.sPaths _).mp hw
    have hd := (word_match_two _ _ _ _ _).mp hm
    rcases cover e he with he | he
    · exact hd.1 ((sh.mem_rows _ _ _).mpr (Or.inr ⟨e.1,he,rfl⟩))
    · exact hd.2 ((sh.mem_rows _ _ _).mpr (Or.inr ⟨e.2,he,rfl⟩))
  · have hu := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hu hv
    subst u; subst v
    refine ⟨word [sh.prev i],by simp [sh.gPaths],?_⟩
    intro w hw hm
    have he : w = word [] := by simpa [sh.pPaths] using hw
    subst w
    exact word_no_match_empty_one _ _ hm

theorem budget_iff (sh : VertexCoverShape g m) (k : Nat) :
    (∃ rs : List (Row n), rs.length ≤ 1+k ∧ Selected rs sh.s sh.t ∧
      ValidNeg g (Selected rs)) ↔
    ∃ ch : List (Fin m), ch.length ≤ k ∧ CoversEdges sh.edges ch := by
  classical
  constructor
  · rintro ⟨rs,hlen,hroot,valid⟩
    let ch := (List.finRange m).filter (fun i => decide (Selected rs sh.p (sh.G i)))
    have hmem : ∀ i, i ∈ ch ↔ Selected rs sh.p (sh.G i) := by
      intro i; simp [ch,List.mem_finRange]
    have nd : ch.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have hsub : sh.rows ch ⊆ rs := by
      intro a ha
      rcases a with ⟨u,v⟩
      rcases (sh.mem_rows ch u v).mp ha with h | ⟨i,hi,h⟩
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        simp only at hu hv
        subst u; subst v; exact hroot
      · have hu := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        simp only at hu hv
        subst u; subst v; exact (hmem i).mp hi
    have hle := (sh.rows_nodup ch nd).length_le_of_subset hsub
    rw [sh.rows_length] at hle
    refine ⟨ch,by omega,?_⟩
    intro e he
    rcases sh.root_forces (Selected rs) valid hroot e he with h | h
    · exact Or.inl ((hmem _).mpr h)
    · exact Or.inr ((hmem _).mpr h)
  · rintro ⟨ch,hch,hcover⟩
    refine ⟨sh.rows ch,?_,(sh.mem_rows _ _ _).mpr (Or.inl rfl),sh.rows_valid ch hcover⟩
    rw [sh.rows_length]
    omega

/-- The full certificate (all vertex rows) always exists. -/
theorem full_exists (sh : VertexCoverShape g m) :
    ∃ c : Table n, checkTable g c = true ∧
      ∀ u v, c.flag u v = true ↔ Selected (sh.rows (List.finRange m)) u v := by
  apply (checked_flags_iff _ _).mpr
  exact sh.rows_valid _ (by
    intro e _
    exact Or.inl (List.mem_finRange e.1))

/-- A certificate preserves the witnesses of another table if every
retained row has exactly the same stored path. -/
def RetainsWitnesses (c full : Table n) : Prop :=
  ∀ u v q, c u v = some q → full u v = some q

/-- Exact Vertex Cover budget for a subtable of any verified full
certificate with exactly all vertex rows and the root.  There is no choice
of new witness in this result: retained paths are unchanged. -/
theorem fixed_witness_budget_iff (sh : VertexCoverShape g m) (full : Table n)
    (hfull : checkTable g full = true)
    (hf : ∀ u v, full.flag u v = true ↔ Selected (sh.rows (List.finRange m)) u v)
    (k : Nat) :
    (∃ rs : List (Row n), rs.length ≤ 1+k ∧ Selected rs sh.s sh.t ∧
      ∃ c : Table n, checkTable g c = true ∧
        (∀ u v, c.flag u v = true ↔ Selected rs u v) ∧ RetainsWitnesses c full) ↔
    ∃ ch : List (Fin m), ch.length ≤ k ∧ CoversEdges sh.edges ch := by
  constructor
  · rintro ⟨rs,hlen,hroot,c,hc,hflag,_⟩
    exact (sh.budget_iff k).mp
      ⟨rs,hlen,hroot,(checked_flags_iff _ _).mp ⟨c,hc,hflag⟩⟩
  · rintro ⟨ch,hch,hcover⟩
    obtain ⟨c,hc,hflag⟩ := (checked_flags_iff _ _).mpr (sh.rows_valid ch hcover)
    refine ⟨sh.rows ch,?_,(sh.mem_rows _ _ _).mpr (Or.inl rfl),c,hc,hflag,?_⟩
    · rw [sh.rows_length]; omega
    · intro u v q hq
      have hsel : Selected (sh.rows ch) u v := (hflag _ _).mp (by simp [Table.flag,hq])
      have hfullsel : Selected (sh.rows (List.finRange m)) u v := by
        apply (sh.mem_rows _ _ _).mpr
        rcases (sh.mem_rows _ _ _).mp hsel with h | ⟨i,_,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i,List.mem_finRange i,h⟩
      have hfullflag := (hf u v).mpr hfullsel
      cases h : full u v with
      | none => simp [Table.flag,h] at hfullflag
      | some q' =>
        have hw := ((checkEntry_some g c u v hq).mp ((checkTable_iff g c).mp hc u v)).1
        have hw' := ((checkEntry_some g full u v h).mp ((checkTable_iff g full).mp hfull u v)).1
        have eq : q' = q := by
          rcases (sh.mem_rows _ _ _).mp hsel with e | ⟨i,_,e⟩
          · have hv := congrArg Prod.snd e
            simp only at hv; subst v
            simp [sh.tPaths] at hw hw'
            exact hw'.trans hw.symm
          · have hv := congrArg Prod.snd e
            simp only at hv; subst v
            simp [sh.gPaths] at hw hw'
            exact hw'.trans hw.symm
        rw [eq]

end VertexCoverShape

#print axioms VertexCoverShape.fixed_witness_budget_iff


/-! A concrete topologically numbered graph for the fixed-witness reduction. -/
namespace VertexConstruction

variable {m : Nat}

def size (edges : List (Fin m × Fin m)) : Nat := m+3+3*edges.length

def p (edges : List (Fin m × Fin m)) : Fin (size edges) :=
  ⟨0,by unfold size; omega⟩

def G (edges : List (Fin m × Fin m)) (i : Fin m) : Fin (size edges) :=
  ⟨i.val+1,by have := i.isLt; unfold size; omega⟩

def prev (edges : List (Fin m × Fin m)) (i : Fin m) : Fin (size edges) :=
  ⟨i.val,by have := i.isLt; unfold size; omega⟩

def X (edges : List (Fin m × Fin m)) : Fin (size edges) :=
  ⟨m+1,by unfold size; omega⟩

def target (edges : List (Fin m × Fin m)) : Fin (size edges) :=
  ⟨m+2,by unfold size; omega⟩

/-- Three vertices for each edge: two arrows and a meet accumulator. -/
def A (edges : List (Fin m × Fin m)) (j : Fin edges.length) : Fin (size edges) :=
  ⟨m+3+3*j.val,by have := j.isLt; unfold size; omega⟩

def B (edges : List (Fin m × Fin m)) (j : Fin edges.length) : Fin (size edges) :=
  ⟨m+3+3*j.val+1,by have := j.isLt; unfold size; omega⟩

def C (edges : List (Fin m × Fin m)) (j : Fin edges.length) : Fin (size edges) :=
  ⟨m+3+3*j.val+2,by have := j.isLt; unfold size; omega⟩

def source (edges : List (Fin m × Fin m)) (h : 0 < edges.length) : Fin (size edges) :=
  C edges ⟨edges.length-1,by omega⟩

def node (edges : List (Fin m × Fin m)) (i : Fin (size edges)) :
    Node (size edges) :=
  if h0 : i.val = 0 then .atom 0
  else if hm : i.val ≤ m then
    .arr ⟨i.val-1,by have := i.isLt; omega⟩ (p edges)
  else if hx : i.val = m+1 then .arr (p edges) (p edges)
  else if ht : i.val = m+2 then .arr (p edges) (X edges)
  else
    let j := (i.val-(m+3))/3
    have hj : j < edges.length := by
      have hh := i.isLt
      unfold size at hh
      dsimp [j]
      omega
    let e := edges[j]
    if ha : (i.val-(m+3))%3 = 0 then .arr (G edges e.2) (p edges)
    else if hb : (i.val-(m+3))%3 = 1 then
      .arr (G edges e.1) ⟨i.val-1,by have := i.isLt; omega⟩
    else .meet ⟨if j = 0 then i.val-1 else i.val-3,by
            have hh := i.isLt
            split <;> omega⟩
          ⟨i.val-1,by have := i.isLt; omega⟩

def graph (edges : List (Fin m × Fin m)) : DAG (size edges) where
  node := node edges
  descending i := by
    by_cases h0 : i.val = 0
    · simp [node,h0]
    by_cases hm : i.val ≤ m
    · simp [node,h0,hm,p]; omega
    by_cases hx : i.val = m+1
    · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_left hx,p]; omega
    by_cases ht : i.val = m+2
    · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_left ht,p,X]; omega
    by_cases ha : (i.val-(m+3))%3 = 0
    · simp [node,h0,hm,hx,ht,ha,G,p]; omega
    by_cases hb : (i.val-(m+3))%3 = 1
    · simp [node,h0,hm,hx,ht,hb,G]; omega
    · simp [node,h0,hm,hx,ht,ha,hb]
      constructor
      · split <;> omega
      · omega

theorem node_p (edges : List (Fin m × Fin m)) :
    node edges (p edges) = .atom 0 := by
  simp [node,p]

theorem node_G (edges : List (Fin m × Fin m)) (i : Fin m) :
    node edges (G edges i) = .arr (prev edges i) (p edges) := by
  have hm : i.val+1 ≤ m := by omega
  simp [node,G,prev,hm]

theorem node_X (edges : List (Fin m × Fin m)) :
    node edges (X edges) = .arr (p edges) (p edges) := by
  simp [node,X]; omega

theorem node_target (edges : List (Fin m × Fin m)) :
    node edges (target edges) = .arr (p edges) (X edges) := by
  simp [node,target]; omega

theorem node_A (edges : List (Fin m × Fin m)) (j : Fin edges.length) :
    node edges (A edges j) = .arr (G edges edges[j.val].2) (p edges) := by
  unfold node
  simp only [A,Fin.val_mk]
  have h0 : m+3+3*j.val ≠ 0 := by omega
  have hm : ¬ m+3+3*j.val ≤ m := by omega
  have hx : m+3+3*j.val ≠ m+1 := by omega
  have ht : m+3+3*j.val ≠ m+2 := by omega
  have hdiv : (m+3+3*j.val-(m+3))/3 = j.val := by omega
  have hmod : (m+3+3*j.val-(m+3))%3 = 0 := by omega
  simp only [dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,dite_eq_left hmod,hdiv]

theorem node_B (edges : List (Fin m × Fin m)) (j : Fin edges.length) :
    node edges (B edges j) = .arr (G edges edges[j.val].1) (A edges j) := by
  unfold node
  simp only [B,Fin.val_mk]
  have h0 : m+3+3*j.val+1 ≠ 0 := by omega
  have hm : ¬ m+3+3*j.val+1 ≤ m := by omega
  have hx : m+3+3*j.val+1 ≠ m+1 := by omega
  have ht : m+3+3*j.val+1 ≠ m+2 := by omega
  have hdiv : (m+3+3*j.val+1-(m+3))/3 = j.val := by omega
  have hm0 : (m+3+3*j.val+1-(m+3))%3 ≠ 0 := by omega
  have hm1 : (m+3+3*j.val+1-(m+3))%3 = 1 := by omega
  simp only [dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,dite_eq_right hm0,dite_eq_left hm1,hdiv,A]
  congr 1

theorem node_C_zero (edges : List (Fin m × Fin m)) (j : Fin edges.length)
    (h : j.val=0) : node edges (C edges j) = .meet (B edges j) (B edges j) := by
  unfold node
  simp [C,B,h]; split <;> simp_all <;> omega

theorem node_C_succ (edges : List (Fin m × Fin m)) (j : Fin edges.length)
    (h : 0<j.val) :
    node edges (C edges j) = .meet (C edges ⟨j.val-1,by have := j.isLt; omega⟩) (B edges j) := by
  unfold node
  simp only [C,Fin.val_mk]
  have h0 : m+3+3*j.val+2 ≠ 0 := by omega
  have hm : ¬ m+3+3*j.val+2 ≤ m := by omega
  have hx : m+3+3*j.val+2 ≠ m+1 := by omega
  have ht : m+3+3*j.val+2 ≠ m+2 := by omega
  have hdiv : (m+3+3*j.val+2-(m+3))/3 = j.val := by omega
  have hm0 : (m+3+3*j.val+2-(m+3))%3 ≠ 0 := by omega
  have hm1 : (m+3+3*j.val+2-(m+3))%3 ≠ 1 := by omega
  have hn : j.val ≠ 0 := by omega
  simp only [dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,dite_eq_right hm0,dite_eq_right hm1,hdiv,ite_eq_right hn,B]
  congr 1 <;> apply Fin.ext <;> simp <;> omega

theorem arr_paths (g : DAG n) (i l r : Fin n) (h : g.node i = .arr l r) :
    g.paths i = (g.paths r).map (GPath.prepend l) := by
  rw [DAG.paths.eq_def,h]

theorem meet_paths (g : DAG n) (i l r : Fin n) (h : g.node i = .meet l r) :
    g.paths i = g.paths l ++ g.paths r := by
  rw [DAG.paths.eq_def,h]

theorem paths_p (edges : List (Fin m × Fin m)) :
    (graph edges).paths (p edges) = [word []] := by
  rw [DAG.paths.eq_def,show (graph edges).node (p edges) = .atom 0 from node_p _]
  rfl

theorem paths_G (edges : List (Fin m × Fin m)) (i : Fin m) :
    (graph edges).paths (G edges i) = [word [prev edges i]] := by
  rw [arr_paths _ _ _ _ (node_G edges i),paths_p]
  rfl

theorem paths_X (edges : List (Fin m × Fin m)) :
    (graph edges).paths (X edges) = [word [p edges]] := by
  rw [arr_paths _ _ _ _ (node_X edges),paths_p]
  rfl

theorem paths_target (edges : List (Fin m × Fin m)) :
    (graph edges).paths (target edges) = [word [p edges,p edges]] := by
  rw [arr_paths _ _ _ _ (node_target edges),paths_X]
  rfl

theorem paths_A (edges : List (Fin m × Fin m)) (j : Fin edges.length) :
    (graph edges).paths (A edges j) = [word [G edges edges[j.val].2]] := by
  rw [arr_paths _ _ _ _ (node_A edges j),paths_p]
  rfl

theorem paths_B (edges : List (Fin m × Fin m)) (j : Fin edges.length) :
    (graph edges).paths (B edges j) =
      [word [G edges edges[j.val].1,G edges edges[j.val].2]] := by
  rw [arr_paths _ _ _ _ (node_B edges j),paths_A]
  rfl

theorem paths_C (edges : List (Fin m × Fin m)) (j : Fin edges.length) (w : GPath (size edges)) :
    w ∈ (graph edges).paths (C edges j) ↔
      ∃ k : Fin edges.length, k.val ≤ j.val ∧
        w = word [G edges edges[k.val].1,G edges edges[k.val].2] := by
  by_cases h : j.val = 0
  · rw [meet_paths _ _ _ _ (node_C_zero edges j h),paths_B]
    simp only [List.mem_append,List.mem_singleton,or_self]
    constructor
    · intro he
      exact ⟨j,Nat.le_refl _,he⟩
    · rintro ⟨k,hk,he⟩
      have : k = j := Fin.ext (by omega)
      subst k
      exact he
  · have hp : 0 < j.val := by omega
    let j' : Fin edges.length := ⟨j.val-1,by have := j.isLt; omega⟩
    rw [meet_paths _ _ _ _ (node_C_succ edges j hp),paths_B]
    rw [List.mem_append,paths_C edges j' w]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨k,hk,he⟩ | he)
      · exact ⟨k,by dsimp [j'] at hk; omega,he⟩
      · exact ⟨j,Nat.le_refl _,he⟩
    · rintro ⟨k,hk,he⟩
      by_cases hkj : k.val = j.val
      · have : k=j := Fin.ext hkj
        subst k
        exact Or.inr he
      · exact Or.inl ⟨k,by dsimp [j']; omega,he⟩
termination_by j.val
decreasing_by omega

/-- The concrete reduction uses one atom and 3 vertices per input edge,
plus a shared tower for vertex labels and the fixed length-two target. -/
def shape (edges : List (Fin m × Fin m)) (h : 0 < edges.length) :
    VertexCoverShape (graph edges) m where
  p := p edges
  s := source edges h
  t := target edges
  G := G edges
  prev := prev edges
  edges := edges
  pPaths := paths_p edges
  tPaths := paths_target edges
  sPaths := by
    intro w
    rw [source,paths_C]
    constructor
    · rintro ⟨k,_,hw⟩
      exact ⟨edges[k.val],List.getElem_mem _,hw⟩
    · rintro ⟨e,he,hw⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨i,hi⟩,by change i ≤ edges.length-1; omega,hw⟩
  gPaths := paths_G edges
  Ginj := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp [G] at hh
    exact hh
  root_set := by
    intro i h
    have hh := congrArg (fun x => (x.1 : Fin (size edges)).val) h
    dsimp [source,C,p] at hh
    omega

theorem fixed_witness_complete (edges : List (Fin m × Fin m)) (h : 0 < edges.length) (k : Nat) :
    ∃ full : Table (size edges),
      checkTable (graph edges) full = true ∧
      ((∃ rs : List (Row (size edges)), rs.length ≤ 1+k ∧
          Selected rs (source edges h) (target edges) ∧
          ∃ c : Table (size edges), checkTable (graph edges) c = true ∧
            (∀ u v, c.flag u v = true ↔ Selected rs u v) ∧
            VertexCoverShape.RetainsWitnesses c full) ↔
        ∃ ch : List (Fin m), ch.length ≤ k ∧ CoversEdges edges ch) := by
  obtain ⟨full,hfull,hf⟩ := (shape edges h).full_exists
  exact ⟨full,hfull,(shape edges h).fixed_witness_budget_iff full hfull hf k⟩

#print axioms fixed_witness_complete

end VertexConstruction


/-! Concrete atomic-codomain Set Cover graph.  Nonempty incidence rows
are presented with a member `first`; this excludes uncovered elements. -/
namespace SetConstruction

variable {m r : Nat}

structure Instance (m r : Nat) where
  inc : Fin r → List (Fin m)
  first : Fin r → Fin m
  first_mem : ∀ e, first e ∈ inc e

def width (m : Nat) := m+1
def base (m : Nat) := m+3
def afterD (m r : Nat) := base m + width m * r
def size (m r : Nat) := afterD m r + 2*r

theorem before_end (e : Fin r) (j : Fin (width m)) :
    base m + width m * e.val + j.val < afterD m r := by
  have he : e.val+1 ≤ r := by omega
  have hp := Nat.mul_le_mul_left (width m) he
  rw [Nat.mul_succ] at hp
  have hj := j.isLt
  unfold afterD
  omega

def p (m r : Nat) : Fin (size m r) :=
  ⟨0,by unfold size afterD width base; omega⟩

def q (m r : Nat) : Fin (size m r) :=
  ⟨1,by unfold size afterD width base; omega⟩

def target (m r : Nat) : Fin (size m r) :=
  ⟨m+2,by unfold size afterD width base; omega⟩

def G (i : Fin m) : Fin (size m r) :=
  ⟨i.val+1,by have := i.isLt; unfold size afterD width base; omega⟩

def prev (i : Fin m) : Fin (size m r) :=
  ⟨i.val,by have := i.isLt; unfold size afterD width base; omega⟩

def W (i : Fin m) : Fin (size m r) :=
  ⟨i.val+2,by have := i.isLt; unfold size afterD width base; omega⟩

def D (e : Fin r) (j : Fin (width m)) : Fin (size m r) :=
  ⟨base m + width m * e.val + j.val,by
    have := before_end e j
    unfold size
    omega⟩

def lastD (e : Fin r) : Fin (size m r) := D e ⟨m,by unfold width; omega⟩

def S (e : Fin r) : Fin (size m r) :=
  ⟨afterD m r + 2*e.val,by have := e.isLt; unfold size; omega⟩

def C (e : Fin r) : Fin (size m r) :=
  ⟨afterD m r + 2*e.val+1,by have := e.isLt; unfold size; omega⟩

def source (h : 0<r) : Fin (size m r) := C ⟨r-1,by omega⟩

def pick (inst : Instance m r) (e : Fin r) (i : Fin m) : Fin m :=
  if i ∈ inst.inc e then i else inst.first e

theorem pick_mem (inst : Instance m r) (e : Fin r) (i : Fin m) :
    pick inst e i ∈ inst.inc e := by
  unfold pick
  split
  · assumption
  · exact inst.first_mem e

/-- Graph layout: atom and towers, fixed target, one meet-chain block per
element, then arrow and accumulator pairs for the source. -/
def node (inst : Instance m r) (i : Fin (size m r)) : Node (size m r) :=
  if h0 : i.val = 0 then .atom 0
  else if hm : i.val ≤ m+1 then
    .arr ⟨i.val-1,by have := i.isLt; omega⟩ (p m r)
  else if ht : i.val = m+2 then .arr (q m r) (p m r)
  else if hd : i.val < afterD m r then
    let v := i.val-base m
    let e : Fin r := ⟨v/width m,by
      apply (Nat.div_lt_iff_lt_mul (by unfold width; omega)).mpr
      unfold afterD at hd
      rw [Nat.mul_comm r (width m)]
      dsimp [v]
      have hb : base m ≤ i.val := by unfold base; omega
      omega⟩
    let j := v % width m
    if hz : j = 0 then .arr (G (inst.first e)) (p m r)
    else
      let x : Fin m := ⟨j-1,by
        have hh : j < width m := Nat.mod_lt v (by unfold width; omega)
        unfold width at hh
        omega⟩
      .meet ⟨i.val-1,by have := i.isLt; omega⟩ (W (pick inst e x))
  else
    let v := i.val-afterD m r
    let e : Fin r := ⟨v/2,by have hh := i.isLt; unfold size at hh; dsimp [v]; omega⟩
    if hz : v%2=0 then .arr (lastD e) (p m r)
    else .meet ⟨if e.val=0 then i.val-1 else i.val-2,by
                   have := i.isLt; split <;> omega⟩
          ⟨i.val-1,by have := i.isLt; omega⟩

def graph (inst : Instance m r) : DAG (size m r) where
  node := node inst
  descending i := by
    by_cases h0 : i.val = 0
    · simp [node,h0]
    by_cases hm : i.val ≤ m+1
    · simp [node,h0,hm,p]; omega
    by_cases ht : i.val = m+2
    · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_left ht,p,q]; omega
    by_cases hd : i.val < afterD m r
    · by_cases hz : (i.val-base m)%width m = 0
      · simp [node,h0,hm,ht,hd,hz,G,p]; omega
      · simp [node,h0,hm,ht,hd,hz,W]; omega
    · by_cases hz : (i.val-afterD m r)%2=0
      · simp [node,h0,hm,ht,hd,hz,p,lastD]
        constructor
        · have hb := before_end (m:=m) (r:=r)
            (⟨(i.val-afterD m r)/2,by have hh := i.isLt; unfold size at hh; omega⟩ : Fin r)
            (⟨m,by unfold width; omega⟩ : Fin (width m))
          unfold D
          exact Nat.lt_of_lt_of_le hb (Nat.le_of_not_gt hd)
        · omega
      · simp [node,h0,hm,ht,hd,hz]
        constructor
        · split <;> omega
        · omega

theorem node_p (inst : Instance m r) :
    node inst (p m r) = .atom 0 := by simp [node,p]

theorem node_q (inst : Instance m r) :
    node inst (q m r) = .arr (p m r) (p m r) := by simp [node,q,p]

theorem node_G (inst : Instance m r) (i : Fin m) :
    node inst (G i) = .arr (prev i) (p m r) := by
  have hm : i.val+1 ≤ m+1 := by omega
  simp [node,G,prev,hm]

theorem node_W (inst : Instance m r) (i : Fin m) :
    node inst (W i) = .arr (G i) (p m r) := by
  have hm : i.val+2 ≤ m+1 := by omega
  simp [node,W,G,hm]

theorem node_target (inst : Instance m r) :
    node inst (target m r) = .arr (q m r) (p m r) := by
  simp [node,target]

theorem D_div (e : Fin r) (j : Fin (width m)) :
    ( (D e j).val-base m)/width m = e.val := by
  unfold D
  rw [show base m + width m * e.val + j.val - base m =
       width m * e.val+j.val by omega]
  rw [Nat.mul_add_div (by unfold width; omega),Nat.div_eq_of_lt j.isLt]
  simp

theorem D_mod (e : Fin r) (j : Fin (width m)) :
    ( (D e j).val-base m)%width m = j.val := by
  unfold D
  rw [show base m + width m * e.val + j.val - base m =
       width m * e.val+j.val by omega]
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem node_D_zero (inst : Instance m r) (e : Fin r) (j : Fin (width m))
    (hz : j.val=0) : node inst (D e j) = .arr (G (inst.first e)) (p m r) := by
  have hv : base m ≤ (D e j).val := by simp only [D,Fin.val_mk]; omega
  have h0 : (D e j).val ≠ 0 := by unfold base at hv; omega
  have hm : ¬ (D e j).val ≤ m+1 := by unfold base at hv; omega
  have ht : (D e j).val ≠ m+2 := by unfold base at hv; omega
  have hd : (D e j).val < afterD m r := before_end e j
  simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right ht,
    dite_eq_left hd,D_div,D_mod,dite_eq_left hz]

theorem node_D_succ (inst : Instance m r) (e : Fin r) (j : Fin (width m))
    (hz : 0<j.val) :
    node inst (D e j) =
      .meet (D e ⟨j.val-1,by have := j.isLt; omega⟩)
        (W (pick inst e ⟨j.val-1,by have := j.isLt; unfold width at this; omega⟩)) := by
  have hv : base m ≤ (D e j).val := by simp only [D,Fin.val_mk]; omega
  have h0 : (D e j).val ≠ 0 := by unfold base at hv; omega
  have hm : ¬ (D e j).val ≤ m+1 := by unfold base at hv; omega
  have ht : (D e j).val ≠ m+2 := by unfold base at hv; omega
  have hd : (D e j).val < afterD m r := before_end e j
  have hn : j.val ≠ 0 := by omega
  simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right ht,
    dite_eq_left hd,D_div,D_mod,dite_eq_right hn]
  congr 1 <;> apply Fin.ext <;> simp [D] <;> omega

theorem node_S (inst : Instance m r) (e : Fin r) :
    node inst (S e) = .arr (lastD e) (p m r) := by
  have hv : base m ≤ (S (m:=m) e).val := by simp only [S,afterD,Fin.val_mk]; omega
  have h0 : (S (m:=m) e).val ≠ 0 := by unfold base at hv; omega
  have hm : ¬ (S (m:=m) e).val ≤ m+1 := by unfold base at hv; omega
  have ht : (S (m:=m) e).val ≠ m+2 := by unfold base at hv; omega
  have hd : ¬ (S (m:=m) e).val < afterD m r := by simp only [S,Fin.val_mk]; omega
  have hdiv : ((S (m:=m) e).val-afterD m r)/2 = e.val := by simp only [S,Fin.val_mk]; omega
  have hz : ((S (m:=m) e).val-afterD m r)%2=0 := by simp only [S,Fin.val_mk]; omega
  simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right ht,
    dite_eq_right hd,hdiv,dite_eq_left hz]

theorem node_C_zero (inst : Instance m r) (e : Fin r) (h : e.val=0) :
    node inst (C e) = .meet (S e) (S e) := by
  have hv : base m ≤ (C (m:=m) e).val := by simp only [C,afterD,Fin.val_mk]; omega
  have h0 : (C (m:=m) e).val ≠ 0 := by unfold base at hv; omega
  have hm : ¬ (C (m:=m) e).val ≤ m+1 := by unfold base at hv; omega
  have ht : (C (m:=m) e).val ≠ m+2 := by unfold base at hv; omega
  have hd : ¬ (C (m:=m) e).val < afterD m r := by simp only [C,Fin.val_mk]; omega
  have hdiv : ((C (m:=m) e).val-afterD m r)/2 = e.val := by simp only [C,Fin.val_mk]; omega
  have hz : ¬ ((C (m:=m) e).val-afterD m r)%2=0 := by simp only [C,Fin.val_mk]; omega
  simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right ht,
    dite_eq_right hd,hdiv,dite_eq_right hz,h]
  congr 1 <;> apply Fin.ext <;> simp [C,S] <;> omega

theorem node_C_succ (inst : Instance m r) (e : Fin r) (h : 0<e.val) :
    node inst (C e) = .meet (C ⟨e.val-1,by have := e.isLt; omega⟩) (S e) := by
  have hv : base m ≤ (C (m:=m) e).val := by simp only [C,afterD,Fin.val_mk]; omega
  have h0 : (C (m:=m) e).val ≠ 0 := by unfold base at hv; omega
  have hm : ¬ (C (m:=m) e).val ≤ m+1 := by unfold base at hv; omega
  have ht : (C (m:=m) e).val ≠ m+2 := by unfold base at hv; omega
  have hd : ¬ (C (m:=m) e).val < afterD m r := by simp only [C,Fin.val_mk]; omega
  have hdiv : ((C (m:=m) e).val-afterD m r)/2 = e.val := by simp only [C,Fin.val_mk]; omega
  have hz : ¬ ((C (m:=m) e).val-afterD m r)%2=0 := by simp only [C,Fin.val_mk]; omega
  have hn : e.val ≠ 0 := by omega
  simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right ht,
    dite_eq_right hd,hdiv,dite_eq_right hz,ite_eq_right hn]
  congr 1 <;> apply Fin.ext <;> simp [C] <;> omega


open VertexConstruction (arr_paths meet_paths)

theorem paths_p (inst : Instance m r) :
    (graph inst).paths (p m r) = [word []] := by
  rw [DAG.paths.eq_def,show (graph inst).node (p m r) = .atom 0 from node_p inst]
  rfl

theorem paths_q (inst : Instance m r) :
    (graph inst).paths (q m r) = [word [p m r]] := by
  rw [arr_paths _ _ _ _ (node_q inst),paths_p]; rfl

theorem paths_G (inst : Instance m r) (i : Fin m) :
    (graph inst).paths (G i) = [word [prev i]] := by
  rw [arr_paths _ _ _ _ (node_G inst i),paths_p]; rfl

theorem paths_W (inst : Instance m r) (i : Fin m) :
    (graph inst).paths (W i) = [word [G i]] := by
  rw [arr_paths _ _ _ _ (node_W inst i),paths_p]; rfl

theorem paths_target (inst : Instance m r) :
    (graph inst).paths (target m r) = [word [q m r]] := by
  rw [arr_paths _ _ _ _ (node_target inst),paths_p]; rfl

theorem paths_D (inst : Instance m r) (e : Fin r) (j : Fin (width m))
    (w : GPath (size m r)) :
    w ∈ (graph inst).paths (D e j) ↔
      w = word [G (inst.first e)] ∨
      ∃ i : Fin m, i.val < j.val ∧ i ∈ inst.inc e ∧ w = word [G i] := by
  by_cases hz : j.val=0
  · rw [arr_paths _ _ _ _ (node_D_zero inst e j hz), paths_p]
    change w ∈ [word [G (inst.first e)]] ↔ _
    simp only [List.mem_singleton,hz,Nat.not_lt_zero,false_and,exists_false,or_false]
  · have hp : 0<j.val := by omega
    let j' : Fin (width m) := ⟨j.val-1,by have := j.isLt; omega⟩
    let i : Fin m := ⟨j.val-1,by have := j.isLt; unfold width at this; omega⟩
    rw [meet_paths _ _ _ _ (node_D_succ inst e j hp), paths_W]
    rw [List.mem_append,paths_D inst e j' w]
    simp only [List.mem_singleton]
    constructor
    · rintro ((he | ⟨k,hk,hm,he⟩) | he)
      · exact Or.inl he
      · exact Or.inr ⟨k,by change k.val < j.val-1 at hk; omega,hm,he⟩
      · change w = word [G (pick inst e i)] at he
        by_cases hmem : i ∈ inst.inc e
        · refine Or.inr ⟨i,by change j.val-1<j.val; omega,hmem,?_⟩
          simpa [pick,hmem] using he
        · exact Or.inl (by simpa [pick,hmem] using he)
    · rintro (he | ⟨k,hk,hm,he⟩)
      · exact Or.inl (Or.inl he)
      · by_cases hki : k.val = j.val-1
        · have hki' : k=i := Fin.ext hki
          subst k
          apply Or.inr
          change w = word [G (pick inst e i)]
          simpa [pick,hm] using he
        · exact Or.inl (Or.inr ⟨k,by change k.val < j.val-1; omega,hm,he⟩)
termination_by j.val
decreasing_by omega

theorem paths_lastD (inst : Instance m r) (e : Fin r) (w : GPath (size m r)) :
    w ∈ (graph inst).paths (lastD e) ↔
      ∃ i ∈ inst.inc e, w = word [G i] := by
  rw [lastD,paths_D]
  constructor
  · rintro (he | ⟨i,_,hm,he⟩)
    · exact ⟨inst.first e,inst.first_mem e,he⟩
    · exact ⟨i,hm,he⟩
  · rintro ⟨i,hm,he⟩
    exact Or.inr ⟨i,i.isLt,hm,he⟩

theorem paths_S (inst : Instance m r) (e : Fin r) :
    (graph inst).paths (S e) = [word [lastD e]] := by
  rw [arr_paths _ _ _ _ (node_S inst e),paths_p]; rfl

theorem paths_C (inst : Instance m r) (e : Fin r) (w : GPath (size m r)) :
    w ∈ (graph inst).paths (C e) ↔
      ∃ i : Fin r, i.val ≤ e.val ∧ w = word [lastD i] := by
  by_cases h : e.val=0
  · rw [meet_paths _ _ _ _ (node_C_zero inst e h),paths_S]
    simp only [List.mem_append,List.mem_singleton,or_self]
    constructor
    · intro he
      exact ⟨e,Nat.le_refl _,he⟩
    · rintro ⟨i,hi,he⟩
      have : i=e := Fin.ext (by omega)
      subst i; exact he
  · have hp : 0<e.val := by omega
    let e' : Fin r := ⟨e.val-1,by have := e.isLt; omega⟩
    rw [meet_paths _ _ _ _ (node_C_succ inst e hp),paths_S]
    rw [List.mem_append,paths_C inst e' w]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,by change i.val≤e.val-1 at hi; omega,he⟩
      · exact ⟨e,Nat.le_refl _,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases hie : i.val=e.val
      · have : i=e := Fin.ext hie
        subst i; exact Or.inr he
      · exact Or.inl ⟨i,by change i.val≤e.val-1; omega,he⟩
termination_by e.val
decreasing_by omega

/-- The row identities remain distinct even if two elements have the
same incidence list: their block roots occupy distinct graph nodes. -/
def shape (inst : Instance m r) (h : 0<r) : SetCoverShape (graph inst) m r where
  p := p m r
  q := q m r
  s := source h
  t := target m r
  G := G
  D := lastD
  inc := inst.inc
  prev := prev
  pPaths := paths_p inst
  qPaths := paths_q inst
  tPaths := paths_target inst
  sPaths := by
    intro w
    rw [source,paths_C]
    constructor
    · rintro ⟨i,_,he⟩
      exact ⟨i,he⟩
    · rintro ⟨i,he⟩
      exact ⟨i,by change i.val≤r-1; have := i.isLt; omega,he⟩
  dPaths := paths_lastD inst
  gPaths := paths_G inst
  Ginj := by
    intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    simp [G] at hh
    exact hh
  Dinj := by
    intro i j he
    apply Fin.ext
    have hh := congrArg (fun x : Fin (size m r) => (x.val-base m)/width m) he
    change ((D i ⟨m,by unfold width; omega⟩).val-base m)/width m =
      ((D j ⟨m,by unfold width; omega⟩).val-base m)/width m at hh
    simpa only [D_div] using hh
  root_set := by
    intro i he
    have hh := congrArg (fun x : Row (size m r) => x.2.val) he
    simp [target,p] at hh
  root_elem := by
    intro e he
    have hh := congrArg (fun x : Row (size m r) => x.1.val) he
    simp [source,C,q,afterD,base] at hh
  elem_set := by
    intro e i he
    have hh := congrArg (fun x : Row (size m r) => x.2.val) he
    simp [lastD,D,p,base] at hh

theorem checked_budget_complete (inst : Instance m r) (h : 0<r) (k : Nat) :
    (∃ rs : List (Row (size m r)), rs.length ≤ 1+r+k ∧
      Selected rs (source h) (target m r) ∧
      ∃ c : Table (size m r), checkTable (graph inst) c = true ∧
        ∀ u v, c.flag u v = true ↔ Selected rs u v) ↔
    ∃ ch : List (Fin m), ch.length ≤ k ∧ CoversSets inst.inc ch :=
  (shape inst h).checked_budget_iff k

/-- Since every element has a set containing it, every constructed
instance is a genuine non-subtyping judgment. -/
theorem guaranteed_negative (inst : Instance m r) (h : 0<r) :
    ¬ Sub ((graph inst).unfold (source h)) ((graph inst).unfold (target m r)) := by
  obtain ⟨rs,_,hr,c,hc,hflag⟩ := (checked_budget_complete inst h m).mpr
    ⟨List.finRange m,by simp,fun e => ⟨inst.first e,inst.first_mem e,List.mem_finRange _⟩⟩
  exact checkTable_sound _ c hc _ _ ((hflag _ _).mpr hr)

#print axioms checked_budget_complete
#print axioms guaranteed_negative

end SetConstruction

/-! With stored witnesses of length at most one, all dependency rows
are forced: the least certificate is the closure of those dependencies. -/
namespace FixedClosure

variable {n : Nat}

def flag (c : Table n) (x : Row n) : Prop := c.flag x.1 x.2 = true

def Requires (g : DAG n) (full : Table n) (x y : Row n) : Prop :=
  ∃ q p : GPath n,
    full x.1 x.2 = some q ∧ q.domains = [y.1] ∧
    p ∈ g.paths x.1 ∧ p.domains = [y.2] ∧ p.result = q.result

inductive Closure (g : DAG n) (full : Table n) (root : Row n) : Row n → Prop where
  | initial : Closure g full root root
  | step : Closure g full root x → Requires g full x y → Closure g full root y

def ShortWitnesses (c : Table n) : Prop :=
  ∀ s t q, c s t = some q → q.domains.length ≤ 1

/-- A compatible source path against a one-arrow witness forces the
sole domain pair to be selected. -/
theorem forced (g : DAG n) (c : Table n) (hc : checkTable g c = true)
    (h : Requires g c x y) : flag c y := by
  obtain ⟨q,p,hq,hqd,hp,hpd,hr⟩ := h
  have hn := ((checkEntry_some g c x.1 x.2 hq).mp
    ((checkTable_iff g c).mp hc x.1 x.2)).2
  cases hf : c.flag y.1 y.2 with
  | true => exact hf
  | false =>
    exfalso
    apply hn p hp
    refine ⟨?_,hr⟩
    rw [hqd,hpd]
    exact .cons hf .nil

theorem requires_decreases (g : DAG n) (full : Table n)
    (hc : checkTable g full = true) (h : Requires g full x y) :
    y.1.val+y.2.val < x.1.val+x.2.val := by
  obtain ⟨q,p,hq,hqd,hp,hpd,_⟩ := h
  have hqm := ((checkEntry_some g full x.1 x.2 hq).mp
    ((checkTable_iff g full).mp hc x.1 x.2)).1
  have hy₁ := g.domain_lt x.2 hqm y.1 (by rw [hqd]; simp)
  have hy₂ := g.domain_lt x.1 hp y.2 (by rw [hpd]; simp)
  omega

theorem closure_full (g : DAG n) (full : Table n) (root : Row n)
    (hfull : checkTable g full = true) (hr : flag full root)
    (h : Closure g full root x) : flag full x := by
  induction h with
  | initial => exact hr
  | step _ h _ => exact forced g full hfull h

noncomputable def restrict (full : Table n) (keep : Row n → Prop) : Table n := by
  classical
  exact fun s t => if keep (s,t) then full s t else none

theorem restrict_flag (full : Table n) (keep : Row n → Prop) (x : Row n) :
    flag (restrict full keep) x ↔ keep x ∧ flag full x := by
  classical
  rcases x with ⟨s,t⟩
  by_cases h : keep (s,t) <;> simp [restrict,flag,Table.flag,h]

theorem restrict_retains (full : Table n) (keep : Row n → Prop) :
    VertexCoverShape.RetainsWitnesses (restrict full keep) full := by
  classical
  intro u v q h
  by_cases he : keep (u,v)
  · simpa [restrict,he] using h
  · simp [restrict,he] at h

/-- The closure of forced rows, retaining their original witnesses,
is itself an accepted negative table. -/
theorem closure_valid (g : DAG n) (full : Table n) (root : Row n)
    (hfull : checkTable g full = true) (hr : flag full root)
    (hs : ShortWitnesses full) :
    checkTable g (restrict full (Closure g full root)) = true := by
  classical
  let c := restrict full (Closure g full root)
  apply (checkTable_iff g c).mpr
  intro s t
  by_cases hk : Closure g full root (s,t)
  · have hf : flag full (s,t) := closure_full g full root hfull hr hk
    cases hq : full s t with
    | none => simp [flag,Table.flag,hq] at hf
    | some q =>
      have he : c s t = some q := by simp [c,restrict,hk,hq]
      have ⟨hqmem,hno⟩ := (checkEntry_some g full s t hq).mp
        ((checkTable_iff g full).mp hfull s t)
      apply (checkEntry_some g c s t he).mpr
      refine ⟨hqmem,?_⟩
      intro p hp hm
      have hl := hs s t q hq
      cases hqd : q.domains with
      | nil =>
        apply hno p hp
        refine ⟨?_,hm.2⟩
        have hpempty : p.domains = [] := by
          cases hpd : p.domains with
          | nil => rfl
          | cons a as =>
            have hh := hm.1
            rw [hpd,hqd] at hh
            cases hh
        rw [hpempty,hqd]
        exact .nil
      | cons d ds =>
        have hds : ds = [] := by
          rw [hqd] at hl
          cases ds with
          | nil => rfl
          | cons _ _ => simp at hl
        subst ds
        have hh := hm.1
        rw [hqd] at hh
        cases hpd : p.domains with
        | nil =>
          rw [hpd] at hh
          cases hh
        | cons a as =>
          rw [hpd] at hh
          cases hh with
          | cons hfa hrest =>
            cases hrest
            have hreq : Requires g full (s,t) (d,a) :=
              ⟨q,p,hq,hqd,hp,hpd,hm.2⟩
            have hy := Closure.step hk hreq
            have hflag : flag c (d,a) :=
              (restrict_flag full _ _).mpr ⟨hy,closure_full g full root hfull hr hy⟩
            have ht : c.flag d a = true := hflag
            simp_all
  · simp [c,restrict,hk,checkEntry]

/-- Every other accepted subtable with the same saved paths and mandatory
root contains the closure.  Thus the closure has the unique least row
set; no combinatorial search is needed for this fixed-witness case. -/
theorem closure_least (g : DAG n) (full c : Table n) (root : Row n)
    (hc : checkTable g c = true) (hr : flag c root)
    (retains : VertexCoverShape.RetainsWitnesses c full)
    (h : Closure g full root x) : flag c x := by
  induction h with
  | initial => exact hr
  | @step x y hx hreq ih =>
    obtain ⟨q,p,hq,hqd,hp,hpd,hres⟩ := hreq
    cases he : c x.1 x.2 with
    | none => simp [flag,Table.flag,he] at ih
    | some q' =>
      have hh := retains x.1 x.2 q' he
      rw [hq] at hh
      have eq : q=q' := Option.some.inj hh
      subst q'
      exact forced g c hc ⟨q,p,he,hqd,hp,hpd,hres⟩

theorem least_fixed_witness_table (g : DAG n) (full : Table n) (root : Row n)
    (hfull : checkTable g full = true) (hr : flag full root) (hs : ShortWitnesses full) :
    ∃ c : Table n, checkTable g c = true ∧ flag c root ∧
      VertexCoverShape.RetainsWitnesses c full ∧
      ∀ d : Table n, checkTable g d = true → flag d root →
        VertexCoverShape.RetainsWitnesses d full → ∀ x, flag c x → flag d x := by
  refine ⟨restrict full (Closure g full root),closure_valid g full root hfull hr hs,
    (restrict_flag full _ _).mpr ⟨.initial,hr⟩,restrict_retains full _,?_⟩
  intro d hd hroot hret x hx
  exact closure_least g full d root hd hroot hret ((restrict_flag full _ x).mp hx).1

#print axioms requires_decreases
#print axioms least_fixed_witness_table

end FixedClosure


/-! The actual reduction graphs lie in the claimed fragments. -/
namespace SetConstruction

variable {m r : Nat}

theorem arrow_outputs (inst : Instance m r) (i l o : Fin (size m r))
    (h : node inst i = .arr l o) : o = p m r := by
  unfold node at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · dsimp only at h
          split at h
          · cases h; rfl
          · cases h
        · dsimp only at h
          split at h
          · cases h; rfl
          · cases h

theorem atom_label (inst : Instance m r) (i : Fin (size m r)) (a : Nat)
    (h : node inst i = .atom a) : a = 0 := by
  unfold node at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · dsimp only at h; split at h <;> cases h
        · dsimp only at h; split at h <;> cases h

theorem no_top (inst : Instance m r) (i : Fin (size m r)) :
    node inst i ≠ .top := by
  intro h
  unfold node at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · dsimp only at h; split at h <;> cases h
        · dsimp only at h; split at h <;> cases h

/-- Every stored arrow in the actual Set Cover graph returns the atom. -/
theorem atomic_codomain (inst : Instance m r) (i : Fin (size m r)) :
    match (graph inst).node i with
    | .atom a => a=0
    | .top => False
    | .arr _ o => (graph inst).node o = .atom 0
    | .meet _ _ => True := by
  cases h : node inst i with
  | atom a => simpa [graph,h] using atom_label inst i a h
  | top => exact False.elim (no_top inst i h)
  | meet l rr => simp [graph,h]
  | arr l o =>
    have hh := arrow_outputs inst i l o h
    simpa [graph,h,hh] using node_p inst

theorem path_bound (inst : Instance m r) (i : Fin (size m r))
    {w : GPath (size m r)} (hw : w ∈ (graph inst).paths i) :
    w.domains.length ≤ 1 := by
  rw [DAG.paths.eq_def] at hw
  split at hw <;> rename_i h
  · simp at hw
    subst w
    simp
  · simp at hw
  · rename_i l rr
    rcases List.mem_append.mp hw with h | h
    · exact path_bound inst l h
    · exact path_bound inst rr h
  · rename_i l o
    have ho := arrow_outputs inst i l o h
    subst o
    rw [paths_p] at hw
    simp [GPath.prepend,word] at hw
    subst w
    simp
termination_by i.val
decreasing_by
  all_goals
    have hd := (graph inst).descending i
    simp_all

#print axioms atomic_codomain
#print axioms path_bound

end SetConstruction

namespace VertexConstruction

variable {m : Nat}

theorem atom_label (edges : List (Fin m × Fin m)) (i : Fin (size edges)) (a : Nat)
    (h : node edges i = .atom a) : a = 0 := by
  unfold node at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h
          split at h
          · cases h
          · split at h <;> cases h

theorem no_top (edges : List (Fin m × Fin m)) (i : Fin (size edges)) :
    node edges i ≠ .top := by
  intro h
  unfold node at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h
          split at h
          · cases h
          · split at h <;> cases h

/-- The output of every arrow is either the atom itself or an existing
one-arrow chain returning that atom. -/
theorem arrow_outputs (edges : List (Fin m × Fin m)) (i l o : Fin (size edges))
    (h : node edges i = .arr l o) :
    o = p edges ∨ ∃ d, (graph edges).paths o = [word [d]] := by
  by_cases h0 : i.val=0
  · simp [node,h0] at h
  by_cases hm : i.val ≤ m
  · simp only [node,dite_eq_right h0,dite_eq_left hm,Node.arr.injEq] at h
    exact Or.inl h.2.symm
  by_cases hx : i.val=m+1
  · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_left hx,Node.arr.injEq] at h
    exact Or.inl h.2.symm
  by_cases ht : i.val=m+2
  · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_left ht,
      Node.arr.injEq] at h
    exact Or.inr ⟨p edges,h.2 ▸ paths_X edges⟩
  by_cases ha : (i.val-(m+3))%3=0
  · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,
      dite_eq_left ha,Node.arr.injEq] at h
    exact Or.inl h.2.symm
  by_cases hb : (i.val-(m+3))%3=1
  · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,
      dite_eq_right ha,dite_eq_left hb,Node.arr.injEq] at h
    let j : Fin edges.length := ⟨(i.val-(m+3))/3,by have hi := i.isLt; unfold size at hi; omega⟩
    have ho : o = A edges j := by
      apply Fin.ext
      have hh := congrArg Fin.val h.2
      simp only at hh
      simp only [A,Fin.val_mk,j]
      omega
    exact Or.inr ⟨G edges edges[j.val].2,ho.symm ▸ paths_A edges j⟩
  · simp only [node,dite_eq_right h0,dite_eq_right hm,dite_eq_right hx,dite_eq_right ht,
      dite_eq_right ha,dite_eq_right hb] at h
    cases h

theorem path_bound (edges : List (Fin m × Fin m)) (i : Fin (size edges))
    {w : GPath (size edges)} (hw : w ∈ (graph edges).paths i) :
    w.domains.length ≤ 2 := by
  rw [DAG.paths.eq_def] at hw
  split at hw <;> rename_i h
  · simp at hw
    subst w
    simp
  · simp at hw
  · rename_i l rr
    rcases List.mem_append.mp hw with h | h
    · exact path_bound edges l h
    · exact path_bound edges rr h
  · rename_i l o
    rcases arrow_outputs edges i l o h with ho | ⟨d,ho⟩
    · subst o
      rw [paths_p] at hw
      simp [GPath.prepend,word] at hw
      subst w; simp
    · rw [ho] at hw
      simp [GPath.prepend,word] at hw
      subst w; simp
termination_by i.val
decreasing_by
  all_goals
    have hd := (graph edges).descending i
    simp_all

#print axioms path_bound

end VertexConstruction

end BCD.Certificates
