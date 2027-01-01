import BCD
namespace BCD
namespace Sharing

/-- Distinct nested arrows over a single atom form an antichain. -/
def tower : Nat → Ty
  | 0 => AtomicResult.p
  | i+1 => AtomicResult.F (tower i)

theorem tower_sub (i j : Nat) : Sub (tower i) (tower j) ↔ i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => simp; exact .refl _
    | succ j =>
      simp [tower,AtomicResult.p,AtomicResult.F]
      exact OneSided.base_not_arr _
  | succ i =>
    cases j with
    | zero =>
      simp [tower,AtomicResult.p,AtomicResult.F]
      exact OneSided.arr_not_base _
    | succ j =>
      rw [tower,tower,AtomicResult.F_contra,tower_sub j i]
      exact ⟨fun h => congrArg Nat.succ h.symm, fun h => (Nat.succ.inj h).symm⟩
termination_by i+j
decreasing_by omega

def gPath (i : Fin m) : Path := ⟨[tower i.val],0⟩
def atomPath : Path := ⟨[],0⟩
def subsetTy (xs : List (Fin m)) : Ty :=
  xs.foldr (fun i t => tower (i.val+1) ∩ t) AtomicResult.p

theorem paths_subset (xs : List (Fin m)) :
    paths (subsetTy xs) = xs.map gPath ++ [atomPath] := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change paths (tower (i.val+1) ∩ subsetTy is) = _
    rw [paths,ih]
    rfl

theorem gPath_sub (i j : Fin m) : PathLE (gPath i) (gPath j) ↔ i = j := by
  constructor
  · intro h
    cases h.1 with
    | cons hd _ => exact Fin.ext ((tower_sub _ _).mp hd).symm
  · intro h
    subst j
    exact PathLE.refl _

theorem subset_sub (xs ys : List (Fin m)) :
    Sub (subsetTy xs) (subsetTy ys) ↔ ∀ i ∈ ys, i ∈ xs := by
  rw [sub_iff_covers]
  unfold Covers
  rw [paths_subset,paths_subset]
  constructor
  · intro h i hi
    obtain ⟨p,hp,hm⟩ := h (gPath i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    rcases List.mem_append.mp hp with h' | h'
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
      have he := (gPath_sub j i).mp hm
      rwa [he] at hj
    · have he : p = atomPath := List.mem_singleton.mp h'
      subst p
      cases hm.1
  · intro h q hq
    rcases List.mem_append.mp hq with h' | h'
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h'
      exact ⟨gPath i,List.mem_append_left _ (List.mem_map.mpr ⟨i,h i hi,rfl⟩),PathLE.refl _⟩
    · have he : q = atomPath := List.mem_singleton.mp h'
      subst q
      exact ⟨atomPath,List.mem_append_right _ (by simp),PathLE.refl _⟩

def complement (ds : List (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (fun i => !(ds.contains i))

theorem mem_complement (ds : List (Fin m)) (i : Fin m) :
    i ∈ complement ds ↔ i ∉ ds := by
  simp [complement,List.mem_filter,List.mem_finRange]

def allowedTy (ds : List (Fin m)) : Ty := subsetTy (complement ds)
def valueTy (v : Fin m) : Ty := allowedTy [v]

/-- The domain label of any value matches exactly any explicitly allowed subset. -/
theorem value_sub_allowed (v : Fin m) (ds : List (Fin m)) :
    Sub (valueTy v) (allowedTy ds) ↔ v ∈ ds := by
  rw [valueTy,allowedTy,allowedTy,subset_sub]
  constructor
  · intro h
    by_cases he : v ∈ ds
    · exact he
    · have hh := (mem_complement [v] v).mp (h v ((mem_complement ds v).mpr he))
      exact False.elim (hh (by simp))
  · intro hv i hi
    apply (mem_complement [v] i).mpr
    intro hh
    have he : i = v := List.mem_singleton.mp hh
    subst i
    exact ((mem_complement ds v).mp hi) hv

def tuplePath (w : List (Fin m)) : Path := ⟨w.map valueTy,0⟩

def boxPath (ds : List (Fin m)) (k : Nat) : Path :=
  ⟨List.replicate k (allowedTy ds),0⟩

theorem box_domain_match (ds : List (Fin m)) (k : Nat) (w : List (Fin m)) :
    DomainsLE (List.replicate k (allowedTy ds)) (w.map valueTy) ↔
      w.length = k ∧ ∀ v ∈ w, v ∈ ds := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => exact ⟨fun _ => ⟨rfl, by simp⟩,fun _ => .nil⟩
    | cons v vs =>
      constructor
      · intro h; cases h
      · intro h; simp at h
  | succ k ih =>
    cases w with
    | nil =>
      constructor
      · intro h; cases h
      · intro h; simp at h
    | cons v vs =>
      constructor
      · intro h
        cases h with
        | cons h₁ h₂ =>
          obtain ⟨hlen,hh⟩ := (ih _).mp h₂
          exact ⟨by simp [hlen],fun a ha => by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact (value_sub_allowed _ _).mp h₁
            · exact hh a ha⟩
      · rintro ⟨hlen,h⟩
        exact .cons ((value_sub_allowed _ _).mpr (h v (by simp)))
          ((ih _).mpr ⟨by simpa using hlen,fun a ha => h a (by simp [ha])⟩)

theorem box_match (ds : List (Fin m)) (k : Nat) (w : List (Fin m)) :
    PathLE (boxPath ds k) (tuplePath w) ↔ w.length = k ∧ ∀ v ∈ w, v ∈ ds := by
  simp [PathLE,boxPath,tuplePath,box_domain_match]

def boxTy (ds : List (Fin m)) (k : Nat) : Ty :=
  chain (List.replicate k (allowedTy ds)) AtomicResult.p

theorem box_paths (ds : List (Fin m)) (k : Nat) :
    paths (boxTy ds k) = [boxPath ds k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change paths (allowedTy ds ⇒ boxTy ds k) = _
    rw [paths,ih]
    rfl

/-- Each source chain accepts exactly tuples missing a particular set. -/
def source (hs : List (List (Fin m))) (k : Nat) : Ty :=
  hs.foldr (fun h t => boxTy (complement h) k ∩ t) AtomicResult.p

theorem source_paths (hs : List (List (Fin m))) (k : Nat) :
    paths (source hs k) = (hs.map (fun h => boxPath (complement h) k)) ++ [atomPath] := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change paths (boxTy (complement h) k ∩ source hs k) = _
    rw [paths,box_paths,ih]
    rfl

def sumTy (ts : List Ty) (seed : Ty) : Ty :=
  ts.foldr Ty.meet seed

theorem sum_paths (ts : List Ty) (seed : Ty) (p : Path) :
    p ∈ paths (sumTy ts seed) ↔ (∃ t ∈ ts, p ∈ paths t) ∨ p ∈ paths seed := by
  induction ts with
  | nil => simp [sumTy]
  | cons a as ih =>
    change p ∈ paths (a ∩ sumTy as seed) ↔ _
    simp only [paths,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (ha | (⟨t,ht,hp⟩ | hs))
      · exact Or.inl ⟨a,Or.inl rfl,ha⟩
      · exact Or.inl ⟨t,Or.inr ht,hp⟩
      · exact Or.inr hs
    · rintro (⟨t,rfl | ht,hp⟩ | hs)
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨t,ht,hp⟩)
      · exact Or.inr (Or.inr hs)

/-- Alphabet is nonempty. The default first branch is duplicated; this makes
    the fold nonempty without introducing a short path or the universal type. -/
def target (m : Nat) : Nat → Ty
  | 0 => AtomicResult.p
  | k+1 =>
    sumTy ((List.finRange (m+1)).map (fun v => valueTy v ⇒ target m k))
      (valueTy (0 : Fin (m+1)) ⇒ target m k)

theorem target_paths (m k : Nat) (p : Path) :
    p ∈ paths (target m k) ↔ ∃ w : List (Fin (m+1)), w.length = k ∧ p = tuplePath w := by
  induction k generalizing p with
  | zero =>
    constructor
    · intro h
      have he : p = atomPath := List.mem_singleton.mp h
      exact ⟨[],rfl,he⟩
    · rintro ⟨w,hw,rfl⟩
      have he : w = [] := List.length_eq_zero_iff.mp hw
      subst w
      simp [target,AtomicResult.p,paths,tuplePath]
  | succ k ih =>
    rw [target,sum_paths]
    constructor
    · intro h
      have h' : ∃ v : Fin (m+1), p ∈ paths (valueTy v ⇒ target m k) := by
        rcases h with ⟨t,ht,hp⟩ | hp
        · obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
          exact ⟨v,hp⟩
        · exact ⟨0,hp⟩
      obtain ⟨v,hv⟩ := h'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
      obtain ⟨w,hw,rfl⟩ := (ih _).mp hq
      exact ⟨v::w,by simp [hw],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      cases w with
      | nil => simp at hw
      | cons v vs =>
        left
        refine ⟨valueTy v ⇒ target m k,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩,?_⟩
        exact List.mem_map.mpr ⟨tuplePath vs,(ih _).mpr ⟨vs,by simpa using hw,rfl⟩,rfl⟩

theorem source_tuple_match (hs : List (List (Fin m))) (w : List (Fin m)) (k : Nat)
    (hn : 0 < k) (hw : w.length = k) :
    (∃ p ∈ paths (source hs k), PathLE p (tuplePath w)) ↔
      ∃ h ∈ hs, ∀ v ∈ w, v ∉ h := by
  rw [source_paths]
  constructor
  · rintro ⟨p,hp,hm⟩
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,hh⟩ := (box_match _ _ _).mp hm
      exact ⟨b,hb,fun a ha => (mem_complement b a).mp (hh a ha)⟩
    · have he : p = atomPath := List.mem_singleton.mp h
      subst p
      cases w with
      | nil => simp at hw; omega
      | cons a as => cases hm.1
  · rintro ⟨h,hh,hb⟩
    exact ⟨boxPath (complement h) k,List.mem_append_left _ (List.mem_map.mpr ⟨h,hh,rfl⟩),
      (box_match _ _ _).mpr ⟨hw,fun a ha => (mem_complement h a).mpr (hb a ha)⟩⟩

/-- Hitting tuples are exactly negative witnesses. Repetitions allow a
    hitting set of size at most k to be represented by a length-k tuple. -/
theorem hitting_reduction (hs : List (List (Fin (m+1)))) (k : Nat) (hn : 0 < k) :
    (¬ Sub (source hs k) (target m k)) ↔
      ∃ w : List (Fin (m+1)), w.length = k ∧ ∀ h ∈ hs, ∃ v ∈ w, v ∈ h := by
  classical
  rw [sub_iff_covers]
  unfold Covers
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn'
    apply h
    intro p hp
    obtain ⟨w,hw,rfl⟩ := (target_paths m k p).mp hp
    apply (source_tuple_match hs w k hn hw).mpr
    apply Classical.byContradiction
    intro no
    apply hn'
    refine ⟨w,hw,?_⟩
    intro b hb
    apply Classical.byContradiction
    intro nh
    exact no ⟨b,hb,fun v hv hm => nh ⟨v,hv,hm⟩⟩
  · rintro ⟨w,hw,hh⟩ h
    obtain ⟨b,hb,hbad⟩ := (source_tuple_match hs w k hn hw).mp
      (h (tuplePath w) ((target_paths m k _).mpr ⟨w,hw,rfl⟩))
    obtain ⟨v,hv,hvb⟩ := hh b hb
    exact hbad v hv hvb

#print axioms tower_sub
#print axioms value_sub_allowed
#print axioms hitting_reduction
end Sharing
end BCD
