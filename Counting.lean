import BCD

namespace BCD
namespace Counting

/-- The witness consists of an actual target path and the absence of a matching
    source path in the declarative relation. -/
def Missing (g : DAG n) (s t : Fin n) (q : GPath n) : Prop :=
  q ∈ g.paths t ∧ ∀ p ∈ g.paths s,
    ¬ p.matches (fun b a => Sub (g.unfold b) (g.unfold a)) q

/-- In a complete negative table the root's witness can be prescribed;
    it need not be the witness chosen by the canonical table. -/
theorem missing_iff_checked_witness (g : DAG n) (s t : Fin n) (q : GPath n) :
    Missing g s t q ↔ ∃ c : Table n, c s t = some q ∧ checkTable g c = true := by
  classical
  constructor
  · intro h
    have hn : ¬ Sub (g.unfold s) (g.unfold t) := by
      intro hs
      obtain ⟨p, hp, hm⟩ := (g.sub_iff_gpaths s t).mp hs q h.1
      exact h.2 p hp hm
    let c : Table n := fun a b =>
      if a = s ∧ b = t then some q else canonicalTable g a b
    have hc : c s t = some q := by simp [c]
    have hf (a b : Fin n) : c.flag a b = (canonicalTable g).flag a b := by
      by_cases h' : a = s ∧ b = t
      · obtain ⟨rfl,rfl⟩ := h'
        have hcan := (canonicalTable_flag g a b).mpr hn
        simpa [Table.flag, hc] using hcan.symm
      · simp [Table.flag, c, h']
    refine ⟨c,hc,(checkTable_iff g c).mpr ?_⟩
    intro a b
    by_cases he : a = s ∧ b = t
    · obtain ⟨rfl,rfl⟩ := he
      apply (checkEntry_some g c a b hc).mpr
      refine ⟨h.1, ?_⟩
      intro p hp hm
      apply h.2 p hp
      refine ⟨hm.1.monoOn ?_, hm.2⟩
      intro x _ y _ hh
      apply Classical.byContradiction
      intro hh'
      have ht := (canonicalTable_flag g y x).mpr hh'
      rw [hf] at hh
      simp_all
    · cases hv : canonicalTable g a b with
      | none => simp [checkEntry,c,he,hv]
      | some q' =>
        have hv' : c a b = some q' := by simp [c,he,hv]
        have hcan := (checkTable_iff g _).mp (checkTable_complete g) a b
        obtain ⟨hq',hm⟩ := (checkEntry_some g _ a b hv).mp hcan
        apply (checkEntry_some g c a b hv').mpr
        refine ⟨hq',?_⟩
        intro p hp hpm
        exact hm p hp ⟨hpm.1.monoOn (by intro x _ y _ h; simpa [hf] using h),hpm.2⟩
  · rintro ⟨c,hc,hcheck⟩
    obtain ⟨hq,hm⟩ := (checkEntry_some g c s t hc).mp
      ((checkTable_iff g c).mp hcheck s t)
    refine ⟨hq,?_⟩
    intro p hp hpm
    apply hm p hp
    refine ⟨hpm.1.monoOn ?_,hpm.2⟩
    intro x _ y _ hsub
    cases he : c.flag y x with
    | false => rfl
    | true => exact False.elim ((checkTable_sound g c hcheck y x he) hsub)

def Unmatched (s : Ty) (q : Path) : Prop :=
  ∀ p ∈ paths s, ¬ PathLE p q

/-- Counts path occurrences, not proof certificates. The list is a semantic
    specification: it can be exponentially large in the DAG representation. -/
noncomputable def countUnmatched (s t : Ty) : Nat := by
  classical
  exact (paths t).countP fun q => decide (Unmatched s q)

noncomputable def countDAG (g : DAG n) (s t : Fin n) : Nat := by
  classical
  exact (g.paths t).countP fun q => decide (Missing g s t q)

theorem countP_congr_mem {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hh : f a = g a := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [List.countP_cons, hh, ht]

theorem countP_map_eq {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.countP_cons, ih]

theorem missing_expand (g : DAG n) (s t : Fin n) (q : GPath n)
    (hq : q ∈ g.paths t) :
    Missing g s t q ↔ Unmatched (g.unfold s) (q.expand g) := by
  unfold Missing Unmatched
  rw [g.paths_expand s]
  constructor
  · intro h p hp hm
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
    exact h.2 p' hp' ((GPath.matches_expand _ _ _).mp hm)
  · intro h
    refine ⟨hq,?_⟩
    intro p hp hm
    exact h (p.expand g) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      ((GPath.matches_expand _ _ _).mpr hm)

theorem countDAG_eq_unfold (g : DAG n) (s t : Fin n) :
    countDAG g s t = countUnmatched (g.unfold s) (g.unfold t) := by
  classical
  unfold countDAG countUnmatched
  rw [g.paths_expand t, countP_map_eq]
  apply countP_congr_mem
  intro q hq
  have h := missing_expand g s t q hq
  simp [h]

/-- One free bit per layer: the counterexample count is exactly the number
    of words outside the union of the falsifying boxes. -/
noncomputable def countOutside (ps : List Pattern) (n : Nat) : Nat := by
  classical
  exact (words (List.replicate n none)).countP
    (fun w => decide (¬ ∃ p ∈ ps, Fits p w))

theorem count_box_unmatched (ps : List Pattern) (n : Nat) (hn : 0 < n) :
    countUnmatched (OneSided.source ps) (OneSided.target n) = countOutside ps n := by
  classical
  unfold countUnmatched countOutside
  rw [OneSided.paths_target, countP_map_eq]
  apply countP_congr_mem
  intro w hw
  have hlen := (fits_all n w).mp ((words_fits _ _).mp hw)
  have hne : w ≠ [] := by
    intro he
    simp [he] at hlen
    omega
  have he := OneSided.source_match ps w hne
  have h' : Unmatched (OneSided.source ps) (OneSided.bitPath w) ↔
      ¬ ∃ p ∈ ps, Fits p w := by
    simp only [Unmatched, ← he, not_exists, not_and]
  simp [h']

noncomputable def countSatisfying (ps : List Pattern) (n : Nat) : Nat := by
  classical
  exact (words (List.replicate n none)).countP
    (fun w => decide (∀ p ∈ ps, ClauseSat p w))

theorem count_outside_eq_satisfying (ps : List Pattern) (n : Nat)
    (wf : ∀ p ∈ ps, p.length = n) :
    countOutside ps n = countSatisfying ps n := by
  classical
  unfold countOutside countSatisfying
  apply countP_congr_mem
  intro w hw
  have hlen := (fits_all n w).mp ((words_fits _ _).mp hw)
  have he : (¬ ∃ p ∈ ps, Fits p w) ↔ ∀ p ∈ ps, ClauseSat p w := by
    constructor
    · intro h p hp
      apply Classical.byContradiction
      intro hsat
      exact h ⟨p,hp,(fits_iff_falsifies p w ((wf p hp).trans hlen.symm)).mpr hsat⟩
    · rintro h ⟨p,hp,hf⟩
      exact ((fits_iff_falsifies p w ((wf p hp).trans hlen.symm)).mp hf) (h p hp)
  simp [he]

theorem count_cnf_unmatched (ps : List Pattern) (n : Nat) (hn : 0 < n)
    (wf : ∀ p ∈ ps, p.length = n) :
    countUnmatched (OneSided.source ps) (OneSided.target n) = countSatisfying ps n := by
  rw [count_box_unmatched _ _ hn, count_outside_eq_satisfying _ _ wf]

noncomputable def zeroOne (P : Prop) : Nat := by
  classical
  exact if P then 0 else 1

/-- The singleton-path test used for the NP=UP implication. A single outer
    arrow reverses the comparison, and its target has exactly one path. -/
theorem count_singleton (s t : Ty) :
    countUnmatched (t ⇒ OneSided.base) (s ⇒ OneSided.base) =
      zeroOne (Sub s t) := by
  classical
  have hp : paths (s ⇒ OneSided.base) = [⟨[s],0⟩] := rfl
  have hu : Unmatched (t ⇒ OneSided.base) ⟨[s],0⟩ ↔ ¬ Sub s t := by
    simp [Unmatched, paths, OneSided.base, Path.prepend, PathLE]
    constructor
    · intro h hs
      exact h (.cons hs .nil)
    · intro h hd
      cases hd with
      | cons hs _ => exact h hs
  unfold countUnmatched
  rw [hp]
  by_cases h : Sub s t <;> simp [hu,h,zeroOne]

/-- Double reversal preserves direction and still gives a singleton target. -/
theorem count_double_singleton (s t : Ty) :
    countUnmatched (AtomicResult.liftTy s) (AtomicResult.liftTy t) =
      zeroOne (Sub s t) := by
  classical
  change countUnmatched (AtomicResult.F s ⇒ AtomicResult.p)
    (AtomicResult.F t ⇒ AtomicResult.p) = _
  change countUnmatched (AtomicResult.F s ⇒ OneSided.base)
    (AtomicResult.F t ⇒ OneSided.base) = _
  rw [count_singleton, AtomicResult.F_contra]

#print axioms missing_iff_checked_witness
#print axioms countDAG_eq_unfold
#print axioms count_cnf_unmatched
#print axioms count_singleton
#print axioms count_double_singleton
end Counting
end BCD

namespace BCD
namespace OccurrenceCNF

/-- An ordinary CNF indexed by literal occurrences and clauses. Variable
    names are arbitrary naturals; no bound on their magnitude is needed.
    Empty clauses and an empty formula are represented directly. -/
structure Formula (n m : Nat) where
  varName : Fin n → Nat
  sign : Fin n → Bool
  clause : Fin n → Fin m

abbrev Word (n : Nat) := Fin (n+1) → Bool

def Consistent (f : Formula n m) (w : Word n) : Prop :=
  ∀ i j : Fin n, f.varName i = f.varName j → w i.succ = w j.succ

def Satisfied (f : Formula n m) (w : Word n) : Prop :=
  ∀ c : Fin m, ∃ i : Fin n, f.clause i = c ∧ w i.succ = f.sign i

def ValuationSat (f : Formula n m) (v : Nat → Bool) : Prop :=
  ∀ c : Fin m, ∃ i : Fin n, f.clause i = c ∧ v (f.varName i) = f.sign i

def Canonical (f : Formula n m) (v : Nat → Bool) : Prop :=
  ∀ x : Nat, (¬ ∃ i : Fin n, f.varName i = x) → v x = false

def dummyFn (n : Nat) : Fin (n+1) → Option Bool :=
  Fin.cases (some true) (fun _ => none)

def clauseFn (f : Formula n m) (c : Fin m) : Fin (n+1) → Option Bool :=
  Fin.cases (some false) (fun i => if f.clause i = c then some (! f.sign i) else none)

def pairFn (i j : Fin n) : Fin (n+1) → Option Bool :=
  Fin.cases (some false) (fun a => if a = i then some false else if a = j then some true else none)

def pairRow (f : Formula n m) (i j : Fin n) : Pattern :=
  List.ofFn (if f.varName i = f.varName j ∧ i ≠ j then pairFn i j else dummyFn n)

/-- All ordered consistency slots are emitted. Inactive slots use the sentinel
    row, giving fixed-size layout independent of variable names. -/
def patterns (f : Formula n m) : List Pattern :=
  List.ofFn (dummyFn n) ::
    ((List.finRange m).map (fun c => List.ofFn (clauseFn f c)) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).map (pairRow f i)))

theorem fits_ofFn {n : Nat} (p : Fin n → Option Bool) (w : Fin n → Bool) :
    Fits (List.ofFn p) (List.ofFn w) ↔ ∀ i, p i = none ∨ p i = some (w i) := by
  induction n with
  | zero => simp [Fits]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fits,ih,Fin.forall_fin_succ]

theorem fits_dummy (w : Word n) :
    Fits (List.ofFn (dummyFn n)) (List.ofFn w) ↔ w 0 = true := by
  rw [fits_ofFn,Fin.forall_fin_succ]
  simp only [dummyFn,Fin.cases_zero,Fin.cases_succ,Option.some_ne_none,Option.some.injEq,false_or,true_or]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm,fun _ => trivial⟩⟩

theorem fits_clause (f : Formula n m) (c : Fin m) (w : Word n) :
    Fits (List.ofFn (clauseFn f c)) (List.ofFn w) ↔
    w 0 = false ∧ ∀ i : Fin n, f.clause i = c → w i.succ ≠ f.sign i := by
  rw [fits_ofFn,Fin.forall_fin_succ]
  simp only [clauseFn,Fin.cases_zero,Fin.cases_succ,Option.some_ne_none,Option.some.injEq,false_or]
  constructor
  · intro h
    refine ⟨h.1.symm,?_⟩
    intro i hi
    have h1 := h.2 i
    simp [hi] at h1
    cases hs : f.sign i <;> cases hw : w i.succ <;> simp_all
  · intro h
    refine ⟨h.1.symm,?_⟩
    intro i
    by_cases hi : f.clause i = c
    · have h1 := h.2 i hi
      cases hs : f.sign i <;> cases hw : w i.succ <;> simp_all
    · simp [hi]

theorem fits_pair (i j : Fin n) (hij : i ≠ j) (w : Word n) :
    Fits (List.ofFn (pairFn i j)) (List.ofFn w) ↔
    w 0 = false ∧ w i.succ = false ∧ w j.succ = true := by
  rw [fits_ofFn,Fin.forall_fin_succ]
  simp only [pairFn,Fin.cases_zero,Fin.cases_succ,Option.some_ne_none,Option.some.injEq,false_or]
  constructor
  · intro h
    refine ⟨h.1.symm,?_,?_⟩
    · have hi := h.2 i
      simpa using hi
    · have hj := h.2 j
      simpa [Ne.symm hij] using hj
  · rintro ⟨h0,hi,hj⟩
    refine ⟨h0.symm,?_⟩
    intro a
    by_cases he : a = i
    · subst a
      simp [hi]
    · by_cases he' : a = j
      · subst a
        simp [he,hj]
      · simp [he,he']

theorem patterns_wf (f : Formula n m) : ∀ p ∈ patterns f, p.length = n+1 := by
  intro p hp
  unfold patterns at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · rcases List.mem_append.mp hp with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      simp
    · obtain ⟨i,_,hl⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      simp [pairRow]

theorem dummy_mem (f : Formula n m) : List.ofFn (dummyFn n) ∈ patterns f := by
  simp [patterns]

theorem clause_mem (f : Formula n m) (c : Fin m) :
    List.ofFn (clauseFn f c) ∈ patterns f := by
  apply List.mem_cons.mpr
  right
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩

theorem pair_mem (f : Formula n m) (i j : Fin n) :
    pairRow f i j ∈ patterns f := by
  apply List.mem_cons.mpr
  right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

/-- The sentinel removes all padding multiplicity. A word is uncovered
    precisely when it encodes a consistent satisfying valuation. -/
theorem uncovered_iff (f : Formula n m) (w : Word n) :
    (¬ ∃ p ∈ patterns f, Fits p (List.ofFn w)) ↔
      w 0 = false ∧ Consistent f w ∧ Satisfied f w := by
  classical
  constructor
  · intro h
    have hzero : w 0 = false := by
      cases hw : w 0
      · rfl
      · exact False.elim (h ⟨_,dummy_mem f,(fits_dummy w).mpr hw⟩)
    refine ⟨hzero,?_,?_⟩
    · intro i j hv
      apply Classical.byContradiction
      intro hdiff
      have hij : i ≠ j := by
        intro he
        subst j
        exact hdiff rfl
      cases hi : w i.succ <;> cases hj : w j.succ
      · simp_all
      · have hm := (fits_pair i j hij w).mpr ⟨hzero,hi,hj⟩
        exact h ⟨pairRow f i j,pair_mem f i j,by simpa [pairRow,hv,hij] using hm⟩
      · have hm := (fits_pair j i (Ne.symm hij) w).mpr ⟨hzero,hj,hi⟩
        exact h ⟨pairRow f j i,pair_mem f j i,by simpa [pairRow,hv.symm,Ne.symm hij] using hm⟩
      · simp_all
    · intro c
      apply Classical.byContradiction
      intro hn
      have hm : Fits (List.ofFn (clauseFn f c)) (List.ofFn w) := by
        apply (fits_clause f c w).mpr
        refine ⟨hzero,?_⟩
        intro i hi he
        exact hn ⟨i,hi,he⟩
      exact h ⟨_,clause_mem f c,hm⟩
  · rintro ⟨hzero,hcon,hsat⟩ ⟨p,hp,hfit⟩
    unfold patterns at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have he := (fits_dummy w).mp hfit
      simp_all
    · rcases List.mem_append.mp hp with hc | hc
      · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc
        obtain ⟨i,hi,he⟩ := hsat c
        exact ((fits_clause f c w).mp hfit).2 i hi he
      · obtain ⟨i,_,hl⟩ := List.mem_flatMap.mp hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
        by_cases hh : f.varName i = f.varName j ∧ i ≠ j
        · have hm := (fits_pair i j hh.2 w).mp (by simpa [pairRow,hh] using hfit)
          have he := hcon i j hh.1
          simp_all
        · have hm := (fits_dummy w).mp (by simpa [pairRow,hh] using hfit)
          simp_all

def restrict (f : Formula n m) (v : Nat → Bool) : Word n :=
  Fin.cases false (fun i => v (f.varName i))

noncomputable def extend (f : Formula n m) (w : Word n) (x : Nat) : Bool := by
  classical
  exact if h : ∃ i : Fin n, f.varName i = x then w (Classical.choose h).succ else false

theorem extend_occ (f : Formula n m) (w : Word n) (h : Consistent f w) (i : Fin n) :
    extend f w (f.varName i) = w i.succ := by
  classical
  unfold extend
  have he : ∃ j : Fin n, f.varName j = f.varName i := ⟨i,rfl⟩
  rw [dite_eq_left he]
  exact h _ _ (Classical.choose_spec he)

theorem extend_canonical (f : Formula n m) (w : Word n) :
    Canonical f (extend f w) := by
  classical
  intro x hx
  simp [extend,hx]

theorem restrict_ok (f : Formula n m) (v : Nat → Bool) (h : ValuationSat f v) :
    (restrict f v) 0 = false ∧ Consistent f (restrict f v) ∧ Satisfied f (restrict f v) := by
  refine ⟨rfl,?_,?_⟩
  · intro i j he
    simp [restrict,he]
  · intro c
    obtain ⟨i,hi,he⟩ := h c
    exact ⟨i,hi,he⟩

theorem extend_ok (f : Formula n m) (w : Word n)
    (hc : Consistent f w) (hs : Satisfied f w) : ValuationSat f (extend f w) := by
  intro c
  obtain ⟨i,hi,he⟩ := hs c
  exact ⟨i,hi,(extend_occ f w hc i).trans he⟩

theorem restrict_extend (f : Formula n m) (w : Word n)
    (h0 : w 0 = false) (hc : Consistent f w) : restrict f (extend f w) = w := by
  funext x
  refine Fin.cases ?_ (fun i => ?_) x
  · exact h0.symm
  · exact extend_occ f w hc i

theorem extend_restrict (f : Formula n m) (v : Nat → Bool)
    (hc : Canonical f v) : extend f (restrict f v) = v := by
  classical
  funext x
  by_cases he : ∃ i : Fin n, f.varName i = x
  · unfold extend
    rw [dite_eq_left he]
    change v (f.varName (Classical.choose he)) = v x
    rw [Classical.choose_spec he]
  · simp [extend,he,hc x he]

/-- Parsimonious correspondence, expressed as mutually inverse maps on
    the two finite solution sets. Canonical valuations assign false
    outside the occurring variable names. -/
theorem parsimonious (f : Formula n m) :
    (∀ v, ValuationSat f v → Canonical f v →
      (¬ ∃ p ∈ patterns f, Fits p (List.ofFn (restrict f v))) ∧
        extend f (restrict f v) = v) ∧
    (∀ w, (¬ ∃ p ∈ patterns f, Fits p (List.ofFn w)) →
      ValuationSat f (extend f w) ∧ Canonical f (extend f w) ∧
        restrict f (extend f w) = w) := by
  constructor
  · intro v hv hc
    exact ⟨(uncovered_iff f _).mpr (restrict_ok f v hv),extend_restrict f v hc⟩
  · intro w hw
    obtain ⟨h0,hc,hs⟩ := (uncovered_iff f w).mp hw
    exact ⟨extend_ok f w hc hs,extend_canonical f w,restrict_extend f w h0 hc⟩

#print axioms patterns_wf
#print axioms uncovered_iff
#print axioms parsimonious
end OccurrenceCNF
end BCD

namespace BCD
namespace OccurrenceCNF

def wordOfList (w : List Bool) : Word n := fun i => w[i.val]?.getD false

theorem ofFn_wordOfList {w : List Bool} (h : w.length = n+1) :
    List.ofFn (wordOfList (n := n) w) = w := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  simp [wordOfList,List.getElem?_eq_getElem h₂]

theorem wordOfList_ofFn (w : Word n) :
    wordOfList (List.ofFn w) = w := by
  funext i
  unfold wordOfList
  rw [List.getElem?_ofFn]
  simp [i.isLt]

theorem allWords_nodup (n : Nat) : (words (List.replicate n none)).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [List.replicate_succ,words,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact List.Pairwise.map _ (fun a b h he => h (List.cons.inj he).2) ih
    · exact List.Pairwise.map _ (fun a b h he => h (List.cons.inj he).2) ih
    · intro a ha b hb he
      obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
      cases he

/-- No renaming, sorting, or unary expansion of variable identifiers is needed
    for the reduction from ordinary satisfiability. -/
theorem unsat_reduction (f : Formula n m) :
    Sub (OneSided.source (patterns f)) (OneSided.target (n+1)) ↔
      ¬ ∃ v, ValuationSat f v := by
  classical
  rw [OneSided.coverage _ _ (by omega)]
  constructor
  · intro h
    rintro ⟨v,hv⟩
    have hu := (uncovered_iff f _).mpr (restrict_ok f v hv)
    exact hu (h (List.ofFn (restrict f v)) (by simp))
  · intro h w hw
    apply Classical.byContradiction
    intro hu
    let w' : Word n := wordOfList w
    have he : List.ofFn w' = w := ofFn_wordOfList hw
    have hs := (uncovered_iff f w').mp (by rwa [he])
    exact h ⟨extend f w',extend_ok f w' hs.2.1 hs.2.2⟩

noncomputable def uncoveredWords (f : Formula n m) : List (List Bool) := by
  classical
  exact (words (List.replicate (n+1) none)).filter (fun w =>
    decide (¬ ∃ p ∈ patterns f, Fits p w))

noncomputable def satisfyingValuations (f : Formula n m) : List (Nat → Bool) :=
  (uncoveredWords f).map (fun w => extend f (wordOfList w))

theorem uncoveredWords_spec (f : Formula n m) (w : List Bool) :
    w ∈ uncoveredWords f ↔ w.length = n+1 ∧
      ¬ ∃ p ∈ patterns f, Fits p w := by
  classical
  simp [uncoveredWords,List.mem_filter,words_fits,fits_all]

theorem satisfyingValuations_spec (f : Formula n m) (v : Nat → Bool) :
    v ∈ satisfyingValuations f ↔ ValuationSat f v ∧ Canonical f v := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨hlen,hu⟩ := (uncoveredWords_spec f w).mp hw
    have hv : ¬ ∃ p ∈ patterns f, Fits p (List.ofFn (wordOfList (n := n) w)) := by
      rwa [ofFn_wordOfList hlen]
    have h := (parsimonious f).2 _ hv
    exact ⟨h.1,h.2.1⟩
  · rintro ⟨hv,hc⟩
    have hp := (parsimonious f).1 v hv hc
    apply List.mem_map.mpr
    refine ⟨List.ofFn (restrict f v), (uncoveredWords_spec _ _).mpr ⟨by simp,hp.1⟩,?_⟩
    rw [wordOfList_ofFn,hp.2]

theorem satisfyingValuations_nodup (f : Formula n m) :
    (satisfyingValuations f).Nodup := by
  classical
  have hnd : (uncoveredWords f).Nodup := by
    unfold uncoveredWords
    exact List.Pairwise.filter _ (allWords_nodup (n+1))
  unfold satisfyingValuations
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem ?_ hnd
  intro a b ha hb hne he
  obtain ⟨hal,ha'⟩ := (uncoveredWords_spec f a).mp ha
  obtain ⟨hbl,hb'⟩ := (uncoveredWords_spec f b).mp hb
  have haWord : ¬ ∃ p ∈ patterns f, Fits p (List.ofFn (wordOfList (n := n) a)) := by
    rwa [ofFn_wordOfList hal]
  have hbWord : ¬ ∃ p ∈ patterns f, Fits p (List.ofFn (wordOfList (n := n) b)) := by
    rwa [ofFn_wordOfList hbl]
  have haInv := ((parsimonious f).2 _ haWord).2.2
  have hbInv := ((parsimonious f).2 _ hbWord).2.2
  have hw : wordOfList (n := n) a = wordOfList (n := n) b := by
    rw [← haInv, ← hbInv, he]
  apply hne
  calc
    a = List.ofFn (wordOfList (n := n) a) := (ofFn_wordOfList hal).symm
    _ = List.ofFn (wordOfList (n := n) b) := by rw [hw]
    _ = b := ofFn_wordOfList hbl

/-- Actual equality of finite counts, with a complete duplicate-free list of
    canonical satisfying assignments. The enumeration is specification only. -/
theorem count_parsimonious (f : Formula n m) :
    Counting.countUnmatched (OneSided.source (patterns f)) (OneSided.target (n+1)) =
      (satisfyingValuations f).length := by
  rw [Counting.count_box_unmatched _ _ (by omega)]
  unfold Counting.countOutside satisfyingValuations uncoveredWords
  simp [List.countP_eq_length_filter]

#print axioms unsat_reduction
#print axioms satisfyingValuations_spec
#print axioms satisfyingValuations_nodup
#print axioms count_parsimonious
end OccurrenceCNF
end BCD
