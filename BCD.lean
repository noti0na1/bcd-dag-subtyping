import Std

namespace BCD

inductive Ty where
  | atom : Nat → Ty
  | top : Ty
  | meet : Ty → Ty → Ty
  | arr : Ty → Ty → Ty
deriving Repr, DecidableEq

open Ty
infixr:70 " ∩ " => Ty.meet
infixr:60 " ⇒ " => Ty.arr

/-- Standard declarative BCD preorder, with the universal type. -/
inductive Sub : Ty → Ty → Prop where
  | refl (a) : Sub a a
  | trans : Sub a b → Sub b c → Sub a c
  | top (a) : Sub a Ty.top
  | topArr (a) : Sub Ty.top (a ⇒ Ty.top)
  | meetL (a b) : Sub (a ∩ b) a
  | meetR (a b) : Sub (a ∩ b) b
  | meetI : Sub a b → Sub a c → Sub a (b ∩ c)
  | arr : Sub b a → Sub c d → Sub (a ⇒ c) (b ⇒ d)
  | dist (a b c) : Sub ((a ⇒ b) ∩ (a ⇒ c)) (a ⇒ (b ∩ c))

structure Path where
  domains : List Ty
  result : Nat
deriving Repr, DecidableEq

def Path.prepend (a : Ty) (p : Path) : Path := ⟨a :: p.domains, p.result⟩

def paths : Ty → List Path
  | atom k => [⟨[], k⟩]
  | Ty.top => []
  | .meet a b => paths a ++ paths b
  | .arr a b => (paths b).map (Path.prepend a)

def chain : List Ty → Ty → Ty
  | [], b => b
  | a :: as, b => a ⇒ chain as b

def Path.ty (p : Path) : Ty := chain p.domains (atom p.result)

/-- Paths compare domain lists contravariantly and end at the same atom. -/
inductive DomainsLE : List Ty → List Ty → Prop where
  | nil : DomainsLE [] []
  | cons : Sub b a → DomainsLE as bs → DomainsLE (a :: as) (b :: bs)

theorem DomainsLE.trans (h₁ : DomainsLE as bs) (h₂ : DomainsLE bs cs) :
    DomainsLE as cs := by
  induction h₁ generalizing cs with
  | nil => cases h₂; exact .nil
  | cons h hrest ih =>
    cases h₂ with
    | cons g grest => exact .cons (.trans g h) (ih grest)

def PathLE (p q : Path) : Prop :=
  DomainsLE p.domains q.domains ∧ p.result = q.result

theorem domains_refl (as : List Ty) : DomainsLE as as := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons (.refl a) ih

theorem PathLE.refl (p : Path) : PathLE p p := ⟨domains_refl _, rfl⟩

theorem PathLE.trans (h₁ : PathLE p q) (h₂ : PathLE q r) : PathLE p r :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

def Covers (s t : Ty) : Prop :=
  ∀ q ∈ paths t, ∃ p ∈ paths s, PathLE p q

theorem sub_covers (h : Sub s t) : Covers s t := by
  induction h with
  | refl => intro q hq; exact ⟨q, hq, PathLE.refl q⟩
  | trans _ _ ih₁ ih₂ =>
    intro q hq
    obtain ⟨p, hp, hqp⟩ := ih₂ q hq
    obtain ⟨r, hr, hrp⟩ := ih₁ p hp
    exact ⟨r, hr, hrp.trans hqp⟩
  | top => simp [Covers, paths]
  | topArr => simp [Covers, paths]
  | meetL => intro q hq; exact ⟨q, List.mem_append_left _ hq, PathLE.refl q⟩
  | meetR => intro q hq; exact ⟨q, List.mem_append_right _ hq, PathLE.refl q⟩
  | meetI _ _ ih₁ ih₂ =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact ih₁ q h
    · exact ih₂ q h
  | arr hd _ _ ihr =>
    intro q hq
    simp only [paths, List.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨p, hp, hpq⟩ := ihr q hq
    exact ⟨Path.prepend _ p, List.mem_map.mpr ⟨p, hp, rfl⟩,
      ⟨DomainsLE.cons hd hpq.1, hpq.2⟩⟩
  | dist a b c =>
    intro q hq
    simp only [paths, List.mem_map, List.mem_append] at hq ⊢
    obtain ⟨q, hq, rfl⟩ := hq
    refine ⟨Path.prepend a q, ?_, PathLE.refl _⟩
    rcases hq with h | h
    · exact Or.inl ⟨q, h, rfl⟩
    · exact Or.inr ⟨q, h, rfl⟩

theorem path_projection (h : p ∈ paths t) : Sub t p.ty := by
  induction t generalizing p with
  | atom k =>
    simp [paths] at h
    subst p
    exact .refl _
  | top => simp [paths] at h
  | meet a b ih₁ ih₂ =>
    rcases List.mem_append.mp h with h | h
    · exact .trans (.meetL _ _) (ih₁ h)
    · exact .trans (.meetR _ _) (ih₂ h)
  | arr a b _ ih =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact .arr (.refl _) (ih hq)

theorem chain_mono (h : DomainsLE as bs) (r : Nat) :
    Sub (chain as (.atom r)) (chain bs (.atom r)) := by
  induction h with
  | nil => exact .refl _
  | cons hd _ ih => exact .arr hd ih

theorem path_sub (h : PathLE p q) : Sub p.ty q.ty := by
  rcases p with ⟨as, r⟩; rcases q with ⟨bs, k⟩
  obtain ⟨hd, he⟩ := h
  simp only at he
  subst k
  exact chain_mono hd _

theorem chain_top (pre : List Ty) : Sub Ty.top (chain pre Ty.top) := by
  induction pre with
  | nil => exact .refl _
  | cons a pre ih => exact .trans (.topArr a) (.arr (.refl _) ih)

theorem chain_meet (pre : List Ty) (a b : Ty) :
    Sub (chain pre a ∩ chain pre b) (chain pre (a ∩ b)) := by
  induction pre with
  | nil => exact .refl _
  | cons x pre ih => exact .trans (.dist _ _ _) (.arr (.refl _) ih)

theorem chain_append (a b : List Ty) (t : Ty) :
    chain (a ++ b) t = chain a (chain b t) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [chain, ih]

theorem assemble (s t : Ty) (pre : List Ty)
    (h : ∀ p ∈ paths t, Sub s (chain pre p.ty)) :
    Sub s (chain pre t) := by
  induction t generalizing pre with
  | atom k => exact h ⟨[], k⟩ (by simp [paths])
  | top => exact .trans (.top s) (chain_top pre)
  | meet a b ih₁ ih₂ =>
    apply Sub.trans (Sub.meetI (ih₁ pre ?_) (ih₂ pre ?_)) (chain_meet pre a b)
    · intro p hp; exact h p (List.mem_append_left _ hp)
    · intro p hp; exact h p (List.mem_append_right _ hp)
  | arr a b _ ih =>
    have hh : ∀ p ∈ paths b, Sub s (chain (pre ++ [a]) p.ty) := by
      intro p hp
      rw [chain_append]
      exact h (p.prepend a) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have sub := ih (pre ++ [a]) hh
    rw [chain_append] at sub
    exact sub

theorem covers_sub (h : Covers s t) : Sub s t := by
  apply assemble s t []
  intro q hq
  obtain ⟨p, hp, hm⟩ := h q hq
  exact .trans (path_projection hp) (path_sub hm)

theorem sub_iff_covers : Sub s t ↔ Covers s t := ⟨sub_covers, covers_sub⟩

#print axioms sub_iff_covers
end BCD

namespace BCD

/-- Each vertex has at most two children, identified by a node number. -/
inductive Node (n : Nat) where
  | atom : Nat → Node n
  | top : Node n
  | meet : Fin n → Fin n → Node n
  | arr : Fin n → Fin n → Node n
deriving Repr, DecidableEq

structure DAG (n : Nat) where
  node : Fin n → Node n
  descending : ∀ i, match node i with
    | .atom _ | .top => True
    | .meet l r | .arr l r => l.val < i.val ∧ r.val < i.val

def DAG.unfold (g : DAG n) (i : Fin n) : Ty :=
  match _h : g.node i with
  | .atom a => .atom a
  | .top => .top
  | .meet l r => .meet (g.unfold l) (g.unfold r)
  | .arr l r => .arr (g.unfold l) (g.unfold r)
termination_by i.val
decreasing_by
  all_goals
    have h' := g.descending i
    rw [_h] at h'
    first | exact h'.1 | exact h'.2

structure GPath (n : Nat) where
  domains : List (Fin n)
  result : Nat
deriving Repr, DecidableEq

def GPath.prepend (a : Fin n) (p : GPath n) : GPath n :=
  ⟨a :: p.domains, p.result⟩

def GPath.expand (g : DAG n) (p : GPath n) : Path :=
  ⟨p.domains.map g.unfold, p.result⟩

/-- Specification only: the list may have exponentially many entries. -/
def DAG.paths (g : DAG n) (i : Fin n) : List (GPath n) :=
  match _h : g.node i with
  | .atom a => [⟨[], a⟩]
  | .top => []
  | .meet l r => g.paths l ++ g.paths r
  | .arr l r => (g.paths r).map (GPath.prepend l)
termination_by i.val
decreasing_by
  all_goals
    have h' := g.descending i
    rw [_h] at h'
    first | exact h'.1 | exact h'.2

theorem DAG.paths_expand (g : DAG n) (i : Fin n) :
    BCD.paths (g.unfold i) = (g.paths i).map (GPath.expand g) := by
  rw [DAG.unfold.eq_def, DAG.paths.eq_def]
  split <;> rename_i h
  · simp [BCD.paths, GPath.expand]
  · simp [BCD.paths]
  · rename_i l r
    rw [BCD.paths, List.map_append, g.paths_expand l, g.paths_expand r]
  · rename_i l r
    rw [BCD.paths, g.paths_expand r, List.map_map, List.map_map]
    rfl
termination_by i.val
decreasing_by
  all_goals
    have _h' := g.descending i
    simp_all

theorem DAG.domain_lt (g : DAG n) (i : Fin n) {p : GPath n}
    (hp : p ∈ g.paths i) (a : Fin n) (ha : a ∈ p.domains) :
    a.val < i.val := by
  rw [DAG.paths.eq_def] at hp
  split at hp <;> rename_i h
  · simp at hp
    subst p
    simp at ha
  · simp at hp
  · rename_i l r
    have hh := g.descending i
    rw [h] at hh
    rcases List.mem_append.mp hp with hl | hr
    · exact Nat.lt_trans (g.domain_lt l hl a ha) hh.1
    · exact Nat.lt_trans (g.domain_lt r hr a ha) hh.2
  · rename_i l r
    have hh := g.descending i
    rw [h] at hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp [GPath.prepend] at ha
    rcases ha with rfl | ha
    · exact hh.1
    · exact Nat.lt_trans (g.domain_lt r hq a ha) hh.2
termination_by i.val
decreasing_by
  all_goals
    have _h' := g.descending i
    simp_all

/-- Path matching with an arbitrary relation on domain node IDs. -/
inductive RelDomains (R : α → α → Prop) : List α → List α → Prop where
  | nil : RelDomains R [] []
  | cons : R b a → RelDomains R as bs → RelDomains R (a :: as) (b :: bs)

theorem RelDomains.monoOn (h : RelDomains R as bs)
    (f : ∀ a ∈ as, ∀ b ∈ bs, R b a → S b a) : RelDomains S as bs := by
  induction h with
  | nil => exact .nil
  | cons hxy hrest ih =>
    apply RelDomains.cons (f _ (by simp) _ (by simp) hxy)
    apply ih
    intro a ha b hb
    exact f a (by simp [ha]) b (by simp [hb])

theorem domain_map_iff (g : DAG n) (as bs : List (Fin n)) :
    DomainsLE (as.map g.unfold) (bs.map g.unfold) ↔
    RelDomains (fun b a => Sub (g.unfold b) (g.unfold a)) as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
    | cons b bs => constructor <;> intro h <;> cases h
  | cons a as ih =>
    cases bs with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs =>
      constructor
      · intro h
        cases h with
        | cons h₁ h₂ => exact .cons h₁ ((ih _).mp h₂)
      · intro h
        cases h with
        | cons h₁ h₂ => exact .cons h₁ ((ih _).mpr h₂)

def GPath.matches (R : Fin n → Fin n → Prop) (p q : GPath n) : Prop :=
  RelDomains R p.domains q.domains ∧ p.result = q.result

theorem GPath.matches_expand (g : DAG n) (p q : GPath n) :
    PathLE (p.expand g) (q.expand g) ↔
    p.matches (fun b a => Sub (g.unfold b) (g.unfold a)) q := by
  unfold PathLE GPath.expand GPath.matches
  rw [domain_map_iff]

theorem DAG.sub_iff_gpaths (g : DAG n) (s t : Fin n) :
    Sub (g.unfold s) (g.unfold t) ↔
    ∀ q ∈ g.paths t, ∃ p ∈ g.paths s,
      p.matches (fun b a => Sub (g.unfold b) (g.unfold a)) q := by
  rw [sub_iff_covers]
  unfold Covers
  rw [g.paths_expand s, g.paths_expand t]
  constructor
  · intro h q hq
    obtain ⟨pe, hpe, hm⟩ := h (q.expand g) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    exact ⟨p, hp, (GPath.matches_expand _ _ _).mp hm⟩
  · intro h qe hqe
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqe
    obtain ⟨p, hp, hm⟩ := h q hq
    exact ⟨p.expand g, List.mem_map.mpr ⟨p, hp, rfl⟩, (GPath.matches_expand _ _ _).mpr hm⟩

/-- A table of negative claims; each selected pair has one target witness. -/
def ValidNeg (g : DAG n) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ s t, R s t → ∃ q ∈ g.paths t, ∀ p ∈ g.paths s,
    ¬ p.matches (fun b a => ¬ R b a) q

theorem validNeg_sound (g : DAG n) (R : Fin n → Fin n → Prop)
    (valid : ValidNeg g R) (s t : Fin n) (h : R s t) :
    ¬ Sub (g.unfold s) (g.unfold t) := by
  intro actual
  obtain ⟨q, hq, noMatch⟩ := valid s t h
  obtain ⟨p, hp, pm⟩ := (g.sub_iff_gpaths s t).mp actual q hq
  apply noMatch p hp
  refine ⟨pm.1.monoOn ?_, pm.2⟩
  intro a ha b hb sub neg
  exact validNeg_sound g R valid b a neg sub
termination_by s.val + t.val
decreasing_by
  have ha' := g.domain_lt s hp a ha
  have hb' := g.domain_lt t hq b hb
  omega

theorem validNeg_complete (g : DAG n) :
    ValidNeg g (fun s t => ¬ Sub (g.unfold s) (g.unfold t)) := by
  classical
  intro s t h
  rw [g.sub_iff_gpaths] at h
  apply Classical.byContradiction
  intro hn
  apply h
  intro q hq
  apply Classical.byContradiction
  intro hnq
  apply hn
  refine ⟨q, hq, ?_⟩
  intro p hp pm
  apply hnq
  exact ⟨p, hp, ⟨pm.1.monoOn (by
    intro a _ b _ hnn
    exact Classical.byContradiction hnn), pm.2⟩⟩

theorem nonSub_iff_negative_table (g : DAG n) (s t : Fin n) :
    ¬ Sub (g.unfold s) (g.unfold t) ↔
    ∃ R, R s t ∧ ValidNeg g R := by
  constructor
  · intro h
    exact ⟨_, h, validNeg_complete g⟩
  · rintro ⟨R, h, v⟩
    exact validNeg_sound g R v s t h

#print axioms nonSub_iff_negative_table
end BCD

namespace BCD

@[simp] theorem relDomains_nil_nil : RelDomains R [] [] :=
  .nil

@[simp] theorem relDomains_nil_cons : ¬ RelDomains R [] (b :: bs) := by
  intro h; cases h

@[simp] theorem relDomains_cons_nil : ¬ RelDomains R (a :: as) [] := by
  intro h; cases h

@[simp] theorem relDomains_cons_cons :
    RelDomains R (a :: as) (b :: bs) ↔ R b a ∧ RelDomains R as bs := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .cons h₁ h₂

/-- Reachability recurrence, with a fixed target word.
    Memoize (vertex, suffix position) for a polynomial-time implementation. -/
def DAG.matchB (g : DAG n) (ok : Fin n → Fin n → Bool)
    (i : Fin n) (ds : List (Fin n)) (a : Nat) : Bool :=
  match _h : g.node i with
  | .atom b => ds.isEmpty && (b == a)
  | .top => false
  | .meet l r => g.matchB ok l ds a || g.matchB ok r ds a
  | .arr l r => match ds with
    | [] => false
    | d :: rest => ok d l && g.matchB ok r rest a
termination_by i.val
decreasing_by
  all_goals
    have h' := g.descending i
    rw [_h] at h'
    first | exact h'.1 | exact h'.2

theorem DAG.matchB_iff (g : DAG n) (ok : Fin n → Fin n → Bool)
    (i : Fin n) (ds : List (Fin n)) (a : Nat) :
    g.matchB ok i ds a = true ↔
    ∃ p ∈ g.paths i, p.matches (fun b a => ok b a = true) ⟨ds, a⟩ := by
  rw [DAG.matchB.eq_def, DAG.paths.eq_def]
  split <;> rename_i h
  · rename_i b
    cases ds <;> simp [GPath.matches]
  · simp
  · rename_i l r
    rw [Bool.or_eq_true, g.matchB_iff ok l ds a, g.matchB_iff ok r ds a]
    constructor
    · rintro (⟨p, hp, hm⟩ | ⟨p, hp, hm⟩)
      · exact ⟨p, List.mem_append_left _ hp, hm⟩
      · exact ⟨p, List.mem_append_right _ hp, hm⟩
    · rintro ⟨p, hp, hm⟩
      rcases List.mem_append.mp hp with h | h
      · exact Or.inl ⟨p, h, hm⟩
      · exact Or.inr ⟨p, h, hm⟩
  · rename_i l r
    cases ds with
    | nil =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨p,hp,hm⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact relDomains_cons_nil hm.1
    | cons d rest =>
      rw [Bool.and_eq_true, g.matchB_iff ok r rest a]
      constructor
      · rintro ⟨hd, p, hp, hm⟩
        exact ⟨p.prepend l, List.mem_map.mpr ⟨p, hp, rfl⟩, ⟨.cons hd hm.1, hm.2⟩⟩
      · rintro ⟨p, hp, hm⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have ht := relDomains_cons_cons.mp hm.1
        exact ⟨ht.1, q, hq, ⟨ht.2, hm.2⟩⟩
termination_by i.val
decreasing_by
  all_goals
    have hh := g.descending i
    simp_all

theorem relDomains_eq (as bs : List α) :
    RelDomains (fun b a => b = a) as bs ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih, eq_comm]

theorem DAG.pathMemberB_iff (g : DAG n) (i : Fin n) (q : GPath n) :
    g.matchB (fun a b => decide (a = b)) i q.domains q.result = true ↔
    q ∈ g.paths i := by
  rw [DAG.matchB_iff]
  constructor
  · rintro ⟨p, hp, hm⟩
    have hd : p.domains = q.domains :=
      (relDomains_eq _ _).mp (hm.1.monoOn (by intro a _ b _ h; exact of_decide_eq_true h))
    have he : p = q := by
      cases p; cases q; simp_all [GPath.matches]
    rwa [he] at hp
  · intro h
    refine ⟨q,h,?_,rfl⟩
    apply RelDomains.monoOn ((relDomains_eq _ _).mpr rfl)
    intro a _ b _ h
    exact decide_eq_true h

abbrev Table (n : Nat) := Fin n → Fin n → Option (GPath n)

def Table.flag (c : Table n) (s t : Fin n) : Bool := (c s t).isSome

def checkEntry (g : DAG n) (c : Table n) (s t : Fin n) : Bool :=
  match c s t with
  | none => true
  | some q =>
    g.matchB (fun a b => decide (a = b)) t q.domains q.result &&
      !(g.matchB (fun b a => !(c.flag b a)) s q.domains q.result)

def checkTable (g : DAG n) (c : Table n) : Bool :=
  (List.finRange n).all (fun s => (List.finRange n).all (fun t => checkEntry g c s t))

theorem checkEntry_some (g : DAG n) (c : Table n) (s t : Fin n)
    (he : c s t = some q) :
    checkEntry g c s t = true ↔ q ∈ g.paths t ∧
      ∀ p ∈ g.paths s, ¬ p.matches (fun b a => c.flag b a = false) q := by
  unfold checkEntry
  rw [he]
  simp only [Bool.and_eq_true, DAG.pathMemberB_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    intro p hp hm
    have hyes : g.matchB (fun b a => !(c.flag b a)) s q.domains q.result = true :=
      (g.matchB_iff _ _ _ _).mpr ⟨p,hp,⟨hm.1.monoOn (by
        intro a _ b _ h
        simp [h]), hm.2⟩⟩
    simp_all
  · rintro ⟨hq, hn⟩
    refine ⟨hq, ?_⟩
    cases hb : g.matchB (fun b a => !(c.flag b a)) s q.domains q.result with
    | false => rfl
    | true =>
      obtain ⟨p, hp, hm⟩ := (g.matchB_iff _ _ _ _).mp hb
      exact False.elim (hn p hp ⟨hm.1.monoOn (by intro a _ b _ h; simpa using h), hm.2⟩)

theorem checkTable_iff (g : DAG n) (c : Table n) :
    checkTable g c = true ↔ ∀ s t, checkEntry g c s t = true := by
  have mem (i : Fin n) : i ∈ List.finRange n := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  simp [checkTable, List.all_eq_true, mem]

theorem checkTable_sound (g : DAG n) (c : Table n)
    (checked : checkTable g c = true) (s t : Fin n)
    (flag : c.flag s t = true) : ¬ Sub (g.unfold s) (g.unfold t) := by
  apply validNeg_sound g (fun s t => c.flag s t = true) ?_ s t flag
  intro s t hf
  cases h : c s t with
  | none => simp [Table.flag, h] at hf
  | some q =>
    have he := (checkTable_iff g c).mp checked s t
    obtain ⟨hq, hn⟩ := (checkEntry_some g c s t h).mp he
    refine ⟨q, hq, ?_⟩
    intro p hp hm
    exact hn p hp ⟨hm.1.monoOn (by intro a _ b _ h; simpa using h), hm.2⟩

#print axioms checkTable_sound
end BCD

namespace BCD

theorem DAG.path_length_le (g : DAG n) (i : Fin n) {p : GPath n}
    (hp : p ∈ g.paths i) : p.domains.length ≤ i.val := by
  rw [DAG.paths.eq_def] at hp
  split at hp <;> rename_i h
  · simp at hp
    subst p
    simp
  · simp at hp
  · rename_i l r
    have hh := g.descending i
    rw [h] at hh
    rcases List.mem_append.mp hp with hl | hr
    · exact Nat.le_trans (g.path_length_le l hl) (Nat.le_of_lt hh.1)
    · exact Nat.le_trans (g.path_length_le r hr) (Nat.le_of_lt hh.2)
  · rename_i l r
    have hh := g.descending i
    rw [h] at hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have qlen := g.path_length_le r hq
    simp [GPath.prepend]
    omega
termination_by i.val
decreasing_by
  all_goals simp_all

noncomputable def canonicalTable (g : DAG n) : Table n := by
  classical
  exact fun s t =>
    if h : ¬ Sub (g.unfold s) (g.unfold t) then
      some (Classical.choose (validNeg_complete g s t h))
    else none

theorem canonicalTable_flag (g : DAG n) (s t : Fin n) :
    (canonicalTable g).flag s t = true ↔ ¬ Sub (g.unfold s) (g.unfold t) := by
  classical
  by_cases h : ¬ Sub (g.unfold s) (g.unfold t) <;> simp [canonicalTable, Table.flag, h]

theorem checkTable_complete (g : DAG n) :
    checkTable g (canonicalTable g) = true := by
  classical
  apply (checkTable_iff _ _).mpr
  intro s t
  by_cases h : ¬ Sub (g.unfold s) (g.unfold t)
  · have he : canonicalTable g s t = some (Classical.choose (validNeg_complete g s t h)) := by
      simp [canonicalTable, h]
    apply (checkEntry_some g _ s t he).mpr
    have spec := Classical.choose_spec (validNeg_complete g s t h)
    refine ⟨spec.1, ?_⟩
    intro p hp hm
    apply spec.2 p hp
    refine ⟨hm.1.monoOn ?_, hm.2⟩
    intro a _ b _ hf hn
    have hh := (canonicalTable_flag g b a).mpr hn
    simp_all
  · simp [checkEntry, canonicalTable, h]

theorem nonSub_iff_checked_table (g : DAG n) (s t : Fin n) :
    ¬ Sub (g.unfold s) (g.unfold t) ↔
    ∃ c : Table n, c.flag s t = true ∧ checkTable g c = true := by
  constructor
  · intro h
    exact ⟨canonicalTable g, (canonicalTable_flag _ _ _).mpr h, checkTable_complete g⟩
  · rintro ⟨c, h, hc⟩
    exact checkTable_sound g c hc s t h

#print axioms nonSub_iff_checked_table
#print axioms DAG.path_length_le

end BCD

namespace BCD

abbrev Pattern := List (Option Bool)

def bitTy (b : Bool) : Ty := .atom (if b then 1 else 0)
def terminalTy : Ty := .atom 2

def wordPath (w : List Bool) : Path := ⟨w.map bitTy, 2⟩

def box : Pattern → Ty
  | [] => terminalTy
  | some b :: rest => bitTy b ⇒ box rest
  | none :: rest => (bitTy false ⇒ box rest) ∩ (bitTy true ⇒ box rest)

def Fits : Pattern → List Bool → Prop
  | [], [] => True
  | p :: ps, b :: bs => (p = none ∨ p = some b) ∧ Fits ps bs
  | _, _ => False

def words : Pattern → List (List Bool)
  | [] => [[]]
  | some b :: rest => (words rest).map (List.cons b)
  | none :: rest => (words rest).map (List.cons false) ++ (words rest).map (List.cons true)

theorem words_fits (p : Pattern) (w : List Bool) :
    w ∈ words p ↔ Fits p w := by
  induction p generalizing w with
  | nil => cases w <;> simp [words, Fits]
  | cons p ps ih =>
    cases p with
    | none =>
      cases w with
      | nil => simp [words, Fits]
      | cons b bs =>
        cases b <;> simp [words, Fits, ih]
    | some p =>
      cases w with
      | nil => simp [words, Fits]
      | cons b bs =>
        cases p <;> cases b <;> simp [words, Fits, ih]

theorem paths_box (p : Pattern) :
    paths (box p) = (words p).map wordPath := by
  induction p with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | none =>
      simp only [box, paths, words, ih, List.map_append, List.map_map]
      rfl
    | some b =>
      simp only [box, paths, words, ih, List.map_map]
      rfl

theorem atom_sub_atom (i j : Nat) : Sub (.atom i) (.atom j) ↔ i = j := by
  constructor
  · intro h
    obtain ⟨p,hp,hm⟩ := sub_covers h ⟨[], j⟩ (by simp [paths])
    simp [paths] at hp
    subst p
    exact hm.2
  · intro e; subst j; exact .refl _

theorem bit_sub_bit (a b : Bool) : Sub (bitTy a) (bitTy b) ↔ a = b := by
  cases a <;> cases b <;> simp [bitTy, atom_sub_atom]

theorem word_domains_iff (x y : List Bool) :
    DomainsLE (x.map bitTy) (y.map bitTy) ↔ x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨fun _ => rfl, fun _ => .nil⟩
    | cons b bs => constructor <;> intro h <;> cases h
  | cons a as ih =>
    cases y with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs =>
      constructor
      · intro h
        cases h with
        | cons h₁ h₂ =>
          have e := (bit_sub_bit _ _).mp h₁
          have e' := (ih _).mp h₂
          subst b; subst bs; rfl
      · intro e
        cases e
        exact domains_refl _

theorem word_path_match_iff (x y : List Bool) :
    PathLE (wordPath x) (wordPath y) ↔ x = y := by
  simp [PathLE, wordPath, word_domains_iff]

theorem match_box_iff (pat : Pattern) (w : List Bool) :
    (∃ p ∈ paths (box pat), PathLE p (wordPath w)) ↔ Fits pat w := by
  rw [paths_box]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    have e := (word_path_match_iff v w).mp hm
    subst v
    exact (words_fits _ _).mp hv
  · intro h
    exact ⟨wordPath w, List.mem_map.mpr ⟨w, (words_fits _ _).mpr h, rfl⟩, PathLE.refl _⟩

/-- The dummy atom has a different result from every encoded word.
    This makes even the empty union representable without using ω. -/
def boxes : List Pattern → Ty
  | [] => .atom 0
  | p :: ps => box p ∩ boxes ps

theorem match_boxes_iff (ps : List Pattern) (w : List Bool) :
    (∃ p ∈ paths (boxes ps), PathLE p (wordPath w)) ↔
    ∃ pat ∈ ps, Fits pat w := by
  induction ps with
  | nil =>
    constructor
    · rintro ⟨p,hp,hm⟩
      simp [boxes, paths] at hp
      subst p
      have he := hm.2
      simp [wordPath] at he
    · simp
  | cons pat ps ih =>
    constructor
    · rintro ⟨p,hp,hm⟩
      rcases List.mem_append.mp hp with h | h
      · exact ⟨pat, by simp, (match_box_iff _ _).mp ⟨p,h,hm⟩⟩
      · obtain ⟨q,hq,hf⟩ := ih.mp ⟨p,h,hm⟩
        exact ⟨q, by simp [hq], hf⟩
    · rintro ⟨q,hq,hf⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨p,hp,hm⟩ := (match_box_iff _ _).mpr hf
        exact ⟨p,List.mem_append_left _ hp,hm⟩
      · obtain ⟨p,hp,hm⟩ := ih.mpr ⟨q,hq,hf⟩
        exact ⟨p,List.mem_append_right _ hp,hm⟩

theorem fits_all (n : Nat) (w : List Bool) :
    Fits (List.replicate n none) w ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [Fits]
  | succ n ih => cases w <;> simp [List.replicate_succ, Fits, ih]

/-- Semantic exactness of the reduction, using the falsifying box of each clause. -/
theorem box_coverage_reduction (ps : List Pattern) (n : Nat) :
    Sub (boxes ps) (box (List.replicate n none)) ↔
    ∀ w : List Bool, w.length = n → ∃ pat ∈ ps, Fits pat w := by
  rw [sub_iff_covers]
  unfold Covers
  rw [paths_box]
  constructor
  · intro h w hw
    have hw' := (words_fits _ _).mpr ((fits_all _ _).mpr hw)
    exact (match_boxes_iff _ _).mp (h _ (List.mem_map.mpr ⟨w,hw',rfl⟩))
  · intro h q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    exact (match_boxes_iff _ _).mpr (h w ((fits_all _ _).mp ((words_fits _ _).mp hw)))

/-- Each optional bit is the value that falsifies the corresponding literal.
    A clause is satisfied when at least one present literal differs. -/
def ClauseSat : Pattern → List Bool → Prop
  | [], _ => False
  | _, [] => False
  | p :: ps, b :: bs => (∃ v, p = some v ∧ b ≠ v) ∨ ClauseSat ps bs

theorem fits_iff_falsifies (p : Pattern) (w : List Bool)
    (len : p.length = w.length) : Fits p w ↔ ¬ ClauseSat p w := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => simp [Fits, ClauseSat]
    | cons b bs => simp at len
  | cons p ps ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      have hlen : ps.length = bs.length := by simpa using len
      cases p with
      | none => simp [Fits, ClauseSat, ih _ hlen]
      | some v => cases v <;> cases b <;> simp [Fits, ClauseSat, ih _ hlen]

def CNFUnsat (ps : List Pattern) (n : Nat) : Prop :=
  ∀ w : List Bool, w.length = n → ¬ (∀ pat ∈ ps, ClauseSat pat w)

/-- Full logical correctness for the rectangular encoding of CNF.
    Normalizing duplicate literals, dropping tautological clauses and
    writing their falsifying patterns is a polynomial-time preprocessing. -/
theorem cnf_reduction (ps : List Pattern) (n : Nat)
    (wellFormed : ∀ p ∈ ps, p.length = n) :
    Sub (boxes ps) (box (List.replicate n none)) ↔ CNFUnsat ps n := by
  classical
  rw [box_coverage_reduction]
  constructor
  · intro h w hw hall
    obtain ⟨p,hp,hf⟩ := h w hw
    exact ((fits_iff_falsifies p w ((wellFormed p hp).trans hw.symm)).mp hf) (hall p hp)
  · intro h w hw
    apply Classical.byContradiction
    intro no
    apply h w hw
    intro p hp
    apply Classical.byContradiction
    intro hs
    apply no
    exact ⟨p,hp,(fits_iff_falsifies p w ((wellFormed p hp).trans hw.symm)).mpr hs⟩

#print axioms cnf_reduction
end BCD

namespace BCD

/-- A compact topological DAG encoding: each instruction adds one vertex.
    Operand offsets refer backwards into previously created vertices;
    offset 0 denotes the latest vertex, not a copied type. -/
inductive Instr where
  | atom : Nat → Instr
  | arr : Nat → Nat → Instr
  | meet : Nat → Nat → Instr
deriving Repr, DecidableEq

def Instr.valid (i : Instr) (n : Nat) : Prop :=
  match i with
  | .atom _ => True
  | .arr a b | .meet a b => a < n ∧ b < n

def Instr.eval (i : Instr) (st : List Ty) : Ty :=
  let get := fun n => st[n]?.getD Ty.top
  match i with
  | .atom a => .atom a
  | .arr a b => .arr (get a) (get b)
  | .meet a b => .meet (get a) (get b)

def exec : List Instr → List Ty → List Ty
  | [], st => st
  | i :: is, st => exec is (i.eval st :: st)

def CodeValid : List Instr → Nat → Prop
  | [], _ => True
  | i :: is, n => i.valid n ∧ CodeValid is (n + 1)

theorem exec_append (a b : List Instr) (st : List Ty) :
    exec (a ++ b) st = exec b (exec a st) := by
  induction a generalizing st with
  | nil => rfl
  | cons i is ih => simp [exec, ih]

theorem codeValid_append (a b : List Instr) (n : Nat) :
    CodeValid (a ++ b) n ↔ CodeValid a n ∧ CodeValid b (n + a.length) := by
  induction a generalizing n with
  | nil => simp [CodeValid]
  | cons i is ih =>
    simp [CodeValid, ih, Nat.add_assoc, Nat.add_comm 1]
    exact and_assoc.symm

theorem codeValid_mono (a : List Instr) (n m : Nat) (h : n ≤ m) :
    CodeValid a n → CodeValid a m := by
  induction a generalizing n m with
  | nil => simp [CodeValid]
  | cons i is ih =>
    change i.valid n ∧ CodeValid is (n+1) → i.valid m ∧ CodeValid is (m+1)
    rintro ⟨hi, hs⟩
    refine ⟨?_, ih (n+1) (m+1) (by omega) hs⟩
    cases i <;> simp_all [Instr.valid] <;> omega

theorem exec_suffix (code : List Instr) (st : List Ty) :
    ∃ pre, exec code st = pre ++ st ∧ pre.length = code.length := by
  induction code generalizing st with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨pre, he, hlen⟩ := ih (i.eval st :: st)
    exact ⟨pre ++ [i.eval st], by simp [exec, he], by simp [hlen]⟩

theorem exec_old_lookup (code : List Instr) (st : List Ty) (j : Nat) :
    (exec code st)[code.length + j]? = st[j]? := by
  obtain ⟨pre, he, hlen⟩ := exec_suffix code st
  rw [he, ← hlen]
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

/-- Each fixed coordinate adds two instructions; a free coordinate adds five.
    Both arrows of a free coordinate point to one already-created tail. -/
def boxCode : Pattern → List Instr
  | [] => [.atom 2]
  | some b :: rest => boxCode rest ++ [.atom (if b then 1 else 0), .arr 0 1]
  | none :: rest => boxCode rest ++ [.atom 0, .arr 0 1, .atom 1, .arr 0 3, .meet 2 0]

theorem boxCode_nonempty (p : Pattern) : 1 ≤ (boxCode p).length := by
  induction p with
  | nil => simp [boxCode]
  | cons p ps ih =>
    cases p <;> simp [boxCode] <;> omega

theorem boxCode_size (p : Pattern) : (boxCode p).length ≤ 5*p.length + 1 := by
  induction p with
  | nil => simp [boxCode]
  | cons p ps ih =>
    cases p <;> simp [boxCode] <;> omega

theorem boxCode_valid (p : Pattern) (n : Nat) : CodeValid (boxCode p) n := by
  induction p with
  | nil => simp [boxCode, CodeValid, Instr.valid]
  | cons p ps ih =>
    have hn := boxCode_nonempty ps
    cases p <;> simp [boxCode, codeValid_append, ih, CodeValid, Instr.valid] <;> omega

theorem boxCode_eval (p : Pattern) (st : List Ty) :
    ∃ tail, exec (boxCode p) st = box p :: tail := by
  induction p with
  | nil => exact ⟨st,rfl⟩
  | cons p ps ih =>
    obtain ⟨tail, ht⟩ := ih
    cases p with
    | none =>
      rw [boxCode, exec_append, ht]
      exact ⟨(bitTy true ⇒ box ps) :: bitTy true :: (bitTy false ⇒ box ps) ::
        bitTy false :: box ps :: tail, rfl⟩
    | some b =>
      rw [boxCode, exec_append, ht]
      exact ⟨bitTy b :: box ps :: tail, rfl⟩

def boxesCode : List Pattern → List Instr
  | [] => [.atom 0]
  | p :: ps => boxesCode ps ++ boxCode p ++ [.meet 0 (boxCode p).length]

theorem boxesCode_nonempty (ps : List Pattern) : 1 ≤ (boxesCode ps).length := by
  induction ps with
  | nil => simp [boxesCode]
  | cons p ps ih => simp [boxesCode] <;> omega

theorem boxesCode_valid (ps : List Pattern) (n : Nat) : CodeValid (boxesCode ps) n := by
  induction ps with
  | nil => simp [boxesCode, CodeValid, Instr.valid]
  | cons p ps ih =>
    have h₁ := boxCode_nonempty p
    have h₂ := boxesCode_nonempty ps
    simp [boxesCode, codeValid_append, ih, boxCode_valid, CodeValid, Instr.valid]
    omega

theorem boxesCode_eval (ps : List Pattern) (st : List Ty) :
    ∃ tail, exec (boxesCode ps) st = boxes ps :: tail := by
  induction ps with
  | nil => exact ⟨st,rfl⟩
  | cons p ps ih =>
    obtain ⟨tail, he⟩ := ih
    rw [boxesCode, exec_append, exec_append, he]
    have old := exec_old_lookup (boxCode p) (boxes ps :: tail) 0
    simp at old
    obtain ⟨ts, ht⟩ := boxCode_eval p (boxes ps :: tail)
    rw [ht] at old ⊢
    refine ⟨box p :: ts, ?_⟩
    simp [exec, Instr.eval, boxes, old]

theorem boxesCode_size (ps : List Pattern) (n : Nat)
    (h : ∀ p ∈ ps, p.length = n) :
    (boxesCode ps).length ≤ 1 + ps.length * (5*n + 2) := by
  induction ps with
  | nil => simp [boxesCode]
  | cons p ps ih =>
    have h₁ := boxCode_size p
    have h₂ := ih (fun p hp => h p (by simp [hp]))
    have hp := h p (by simp)
    rw [hp] at h₁
    calc
      (boxesCode (p :: ps)).length = (boxesCode ps).length + (boxCode p).length + 1 := by simp [boxesCode, Nat.add_assoc]
      _ ≤ (1 + ps.length * (5*n + 2)) + (5*n+1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add h₂ h₁) 1
      _ = 1 + (p :: ps).length * (5*n + 2) := by
        simp only [List.length_cons, Nat.succ_mul]
        generalize ps.length * (5*n + 2) = k
        omega

/-- The output of the compact encoding has the required subtyping semantics. -/
theorem compact_cnf_reduction (ps : List Pattern) (n : Nat)
    (wf : ∀ p ∈ ps, p.length = n) :
    CodeValid (boxesCode ps) 0 ∧ CodeValid (boxCode (List.replicate n none)) 0 ∧
    (boxesCode ps).length ≤ 1 + ps.length * (5*n + 2) ∧
    (boxCode (List.replicate n none)).length ≤ 5*n+1 ∧
    (Sub ((exec (boxesCode ps) []).headD Ty.top)
        ((exec (boxCode (List.replicate n none)) []).headD Ty.top) ↔ CNFUnsat ps n) := by
  refine ⟨boxesCode_valid _ _, boxCode_valid _ _, boxesCode_size _ _ wf, ?_, ?_⟩
  · simpa using boxCode_size (List.replicate n (none : Option Bool))
  · obtain ⟨left, hl⟩ := boxesCode_eval ps []
    obtain ⟨right, hr⟩ := boxCode_eval (List.replicate n none) []
    rw [hl, hr]
    exact cnf_reduction ps n wf

#print axioms compact_cnf_reduction
end BCD

namespace BCD

/-- The polynomial tabulation used by the verifier. Only positions 0..ds.length
    are accessed. In a serialized table these are explicit Boolean cells. -/
abbrev Grid (n : Nat) := Fin n → Nat → Bool

def gridStep (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n) (i : Fin n) (j : Nat) : Bool :=
  match _h : g.node i with
  | .atom b => (ds.drop j).isEmpty && (b == a)
  | .top => false
  | .meet l r => M l j || M r j
  | .arr l r => match ds.drop j with
    | [] => false
    | d :: _ => ok d l && M r (j+1)

def GridValid (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n) : Prop :=
  ∀ i j, j ≤ ds.length → M i j = gridStep g ok ds a M i j

theorem grid_denotes (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n)
    (valid : GridValid g ok ds a M) (i : Fin n) (j : Nat) (hj : j ≤ ds.length) :
    M i j = g.matchB ok i (ds.drop j) a := by
  rw [valid i j hj, DAG.matchB.eq_def]
  unfold gridStep
  split <;> rename_i h
  · rfl
  · rfl
  · rename_i l r
    rw [grid_denotes g ok ds a M valid l j hj, grid_denotes g ok ds a M valid r j hj]
  · rename_i l r
    cases he : ds.drop j with
    | nil => rfl
    | cons d rest =>
      have hlen := congrArg List.length he
      rw [List.length_drop] at hlen
      have hj' : j+1 ≤ ds.length := by simp at hlen; omega
      have hdrop : ds.drop (j+1) = rest := by
        rw [← List.drop_drop, he]
        rfl
      rw [grid_denotes g ok ds a M valid r (j+1) hj', hdrop]
termination_by i.val
decreasing_by
  all_goals
    have hh := g.descending i
    simp_all

def canonicalGrid (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) : Grid n :=
  fun i j => g.matchB ok i (ds.drop j) a

theorem canonicalGrid_valid (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) :
    GridValid g ok ds a (canonicalGrid g ok ds a) := by
  intro i j _
  unfold canonicalGrid
  rw [DAG.matchB.eq_def]
  unfold gridStep
  split
  · rfl
  · rfl
  · rfl
  · cases h : ds.drop j with
    | nil => rfl
    | cons d rest =>
      have hdrop : ds.drop (j+1) = rest := by
        rw [← List.drop_drop, h]
        rfl
      simp [hdrop]

/-- All cells are checked once. It is also possible to construct the grid
    deterministically by increasing vertex order using exactly this recurrence. -/
def checkGrid (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n) : Bool :=
  (List.finRange n).all (fun i => (List.range (ds.length+1)).all (fun j =>
    M i j == gridStep g ok ds a M i j))

theorem checkGrid_iff (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n) :
    checkGrid g ok ds a M = true ↔ GridValid g ok ds a M := by
  have mem (i : Fin n) : i ∈ List.finRange n := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  simp [checkGrid, List.all_eq_true, mem, GridValid, Nat.lt_succ_iff]

theorem checkedGrid_exact (g : DAG n) (ok : Fin n → Fin n → Bool)
    (ds : List (Fin n)) (a : Nat) (M : Grid n)
    (h : checkGrid g ok ds a M = true) (i : Fin n) :
    M i 0 = g.matchB ok i ds a := by
  simpa using grid_denotes g ok ds a M ((checkGrid_iff _ _ _ _ _).mp h) i 0 (by omega)

#print axioms checkedGrid_exact
#print axioms canonicalGrid_valid
end BCD

namespace BCD.Example

/-- Nodes: 0=a0, 1=a1, 2=r, 3=a0→r, 4=a1→r. -/
def exampleNode (i : Fin 5) : Node 5 :=
  if i.val = 0 then .atom 0
  else if i.val = 1 then .atom 1
  else if i.val = 2 then .atom 2
  else if i.val = 3 then .arr 0 2
  else .arr 1 2

def exampleGraph : DAG 5 where
  node := exampleNode
  descending := by
    intro i
    have hi := i.isLt
    have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases hs with h | h | h | h | h <;> simp [exampleNode, h]

def exampleCertificate : Table 5 := fun s t =>
  if s.val = 1 ∧ t.val = 0 then some ⟨[], 0⟩
  else if s.val = 3 ∧ t.val = 4 then some ⟨[1], 2⟩
  else none

def incompleteCertificate : Table 5 := fun s t =>
  if s.val = 3 ∧ t.val = 4 then some ⟨[1], 2⟩
  else none

def forgedCertificate : Table 5 := fun s t =>
  if s.val = 2 ∧ t.val = 2 then some ⟨[], 2⟩
  else exampleCertificate s t

-- Controls: genuine negative table, missing domain entry, falsely negative reflexive pair.
#eval checkTable exampleGraph exampleCertificate
#eval checkTable exampleGraph incompleteCertificate
#eval checkTable exampleGraph forgedCertificate

-- A one-clause example with two variables, via the compact encoding.
#eval (boxesCode [[some false, some false]]).length
#eval (boxCode [none,none]).length

end BCD.Example

namespace BCD

/-- Convert relative instruction offsets to the absolute topological node IDs
    used in the certificate theorem. Well-formedness rules out underflow. -/
def Code.back (i : Fin n) (offset : Nat) : Fin n :=
  ⟨i.val - (offset + 1), Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

theorem CodeValid.at (c : List Instr) (n : Nat) (h : CodeValid c n)
    (i : Nat) (hi : i < c.length) : (c[i]).valid (n+i) := by
  induction c generalizing n i with
  | nil => simp at hi
  | cons a as ih =>
    change a.valid n ∧ CodeValid as (n+1) at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hil : i < as.length := by simpa using hi
      have hv := ih (n+1) h.2 i hil
      simpa [Nat.add_assoc, Nat.add_comm 1] using hv

def Code.node (c : List Instr) (i : Fin c.length) : Node c.length :=
  match c[i.val] with
  | .atom k => .atom k
  | .arr l r => .arr (back i l) (back i r)
  | .meet l r => .meet (back i l) (back i r)

def Code.dag (c : List Instr) (h : CodeValid c 0) : DAG c.length where
  node := Code.node c
  descending := by
    intro i
    have v := CodeValid.at c 0 h i.val i.isLt
    cases he : c[i.val] with
    | atom a => simp [Code.node, he]
    | arr l r =>
      simp [he, Instr.valid] at v
      simp [Code.node, he, Code.back]
      omega
    | meet l r =>
      simp [he, Instr.valid] at v
      simp [Code.node, he, Code.back]
      omega

/-- Denotation of node i by evaluating the prefix ending at that node. -/
def Code.value (c : List Instr) (i : Fin c.length) : Ty :=
  (exec (c.take (i.val+1)) []).headD Ty.top

theorem Code.value_step (c : List Instr) (i : Fin c.length) :
    value c i = (c[i.val]).eval (exec (c.take i.val) []) := by
  rw [value, List.take_succ_eq_append_getElem i.isLt, exec_append]
  rfl

theorem Code.back_value (c : List Instr) (i : Fin c.length) (a : Nat)
    (ha : a < i.val) :
    ((exec (c.take i.val) [])[a]?).getD Ty.top = value c (back i a) := by
  unfold value
  have hji : (back i a).val+1 ≤ i.val := by simp [back]; omega
  let pre := c.take ((back i a).val+1)
  let rest := (c.take i.val).drop ((back i a).val+1)
  have ht : c.take i.val = pre ++ rest := by
    have hp : (c.take i.val).take ((back i a).val+1) = pre := by
      simp [pre, List.take_take, Nat.min_eq_left hji]
    rw [← hp]
    exact (List.take_append_drop ((back i a).val+1) (c.take i.val)).symm
  have hlen : rest.length = a := by
    simp [rest, List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt), back]
    omega
  rw [ht, exec_append]
  have hlookup := exec_old_lookup rest (exec pre []) 0
  rw [hlen, Nat.add_zero] at hlookup
  rw [hlookup]
  change ((exec pre [])[0]?).getD Ty.top = (exec pre []).headD Ty.top
  cases exec pre [] <;> rfl

theorem Code.dag_unfold (c : List Instr) (h : CodeValid c 0) (i : Fin c.length) :
    (dag c h).unfold i = value c i := by
  rw [DAG.unfold.eq_def, value_step]
  have v := CodeValid.at c 0 h i.val i.isLt
  cases he : c[i.val] with
  | atom a =>
    have hn : (dag c h).node i = .atom a := by
      change Code.node c i = _
      unfold Code.node
      rw [he]
    rw [hn]
    rfl
  | arr l r =>
    have hn : (dag c h).node i = .arr (back i l) (back i r) := by
      change Code.node c i = _
      unfold Code.node
      rw [he]
    rw [hn]
    simp [he, Instr.valid] at v
    change (dag c h).unfold (back i l) ⇒ (dag c h).unfold (back i r) =
      (((exec (c.take i.val) [])[l]?).getD Ty.top ⇒ ((exec (c.take i.val) [])[r]?).getD Ty.top)
    rw [back_value c i l v.1, back_value c i r v.2,
      dag_unfold c h (back i l), dag_unfold c h (back i r)]
  | meet l r =>
    have hn : (dag c h).node i = .meet (back i l) (back i r) := by
      change Code.node c i = _
      unfold Code.node
      rw [he]
    rw [hn]
    simp [he, Instr.valid] at v
    change (dag c h).unfold (back i l) ∩ (dag c h).unfold (back i r) =
      (((exec (c.take i.val) [])[l]?).getD Ty.top ∩ ((exec (c.take i.val) [])[r]?).getD Ty.top)
    rw [back_value c i l v.1, back_value c i r v.2,
      dag_unfold c h (back i l), dag_unfold c h (back i r)]
termination_by i.val
decreasing_by
  all_goals
    have _hh := CodeValid.at c 0 h i.val i.isLt
    simp_all [Instr.valid, back] <;> omega

def Code.root (c : List Instr) (hn : 0 < c.length) : Fin c.length :=
  ⟨c.length - 1, by omega⟩

theorem Code.dag_root (c : List Instr) (h : CodeValid c 0) (hn : 0 < c.length) :
    (dag c h).unfold (root c hn) = (exec c []).headD Ty.top := by
  rw [dag_unfold]
  unfold value
  have he : (root c hn).val + 1 = c.length := by simp [root]; omega
  simp [he]

#print axioms Code.dag_unfold
#print axioms Code.dag_root
end BCD

namespace BCD

/-- Both roots of the reduction can be placed in a single finite DAG.
    The output size is linear in the total rectangular pattern length. -/
theorem cnf_reduction_dag (ps : List Pattern) (n : Nat)
    (wf : ∀ p ∈ ps, p.length = n) :
    ∃ N : Nat, ∃ g : DAG N, ∃ s t : Fin N,
      N ≤ (1 + ps.length * (5*n+2)) + (5*n+1) ∧
      (Sub (g.unfold s) (g.unfold t) ↔ CNFUnsat ps n) := by
  let l := boxesCode ps
  let r := boxCode (List.replicate n none)
  let c := l ++ r
  have hl : 1 ≤ l.length := boxesCode_nonempty _
  have hr : 1 ≤ r.length := boxCode_nonempty _
  have hlen : c.length = l.length+r.length := List.length_append
  have hv : CodeValid c 0 := (codeValid_append l r 0).mpr
    ⟨boxesCode_valid _ _, boxCode_valid _ _⟩
  let g := Code.dag c hv
  let s : Fin c.length := ⟨l.length-1, by omega⟩
  let t := Code.root c (by omega)
  have hs : g.unfold s = boxes ps := by
    change (Code.dag c hv).unfold s = boxes ps
    rw [Code.dag_unfold]
    unfold Code.value
    have he : s.val+1 = l.length := by dsimp [s]; omega
    rw [he]
    change (exec ((l++r).take l.length) []).headD Ty.top = _
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    obtain ⟨tail, ht⟩ := boxesCode_eval ps []
    rw [show l = boxesCode ps from rfl, ht]
    rfl
  have ht : g.unfold t = box (List.replicate n none) := by
    change (Code.dag c hv).unfold (Code.root c _) = _
    rw [Code.dag_root]
    change (exec (l++r) []).headD Ty.top = _
    rw [exec_append]
    obtain ⟨tail, hh⟩ := boxCode_eval (List.replicate n none) (exec l [])
    rw [show r = boxCode (List.replicate n none) from rfl, hh]
    rfl
  refine ⟨c.length,g,s,t,?_,?_⟩
  · have h₁ : l.length ≤ 1 + ps.length * (5*n+2) := boxesCode_size ps n wf
    have h₂ : r.length ≤ 5*n+1 := by simpa [r] using boxCode_size (List.replicate n (none : Option Bool))
    rw [hlen]
    exact Nat.add_le_add h₁ h₂
  · rw [hs,ht]
    exact cnf_reduction ps n wf

#print axioms cnf_reduction_dag
end BCD

namespace BCD
namespace OneSided

/-- All types in the reduction use just one atom. The two bit labels
    are incomparable, but both are subtypes of the wildcard atom. -/
def base : Ty := .atom 0
def label (b : Bool) : Ty :=
  base ∩ (if b then (base ⇒ base) ⇒ base else base ⇒ base)

theorem label_base (b : Bool) : Sub (label b) base := by
  exact .meetL _ _

theorem base_not_arr (d : Ty) : ¬ Sub base (d ⇒ base) := by
  intro h
  obtain ⟨p,hp,hm⟩ := sub_covers h ⟨[d],0⟩ (by simp [paths, base, Path.prepend])
  simp [paths, base] at hp
  subst p
  cases hm.1

theorem arr_not_base (d : Ty) : ¬ Sub (d ⇒ base) base := by
  intro h
  obtain ⟨p,hp,hm⟩ := sub_covers h ⟨[],0⟩ (by simp [paths, base])
  simp [paths, base, Path.prepend] at hp
  subst p
  cases hm.1

theorem label_sub_label (a b : Bool) : Sub (label a) (label b) ↔ a = b := by
  cases a <;> cases b
  · simp; exact .refl _
  · simp
    intro h
    have hc := sub_covers h
    obtain ⟨p,hp,hm⟩ := hc ⟨[base ⇒ base],0⟩ (by simp [label, paths, base, Path.prepend])
    simp [label, paths, base, Path.prepend] at hp
    rcases hp with rfl | rfl
    · cases hm.1
    · cases hm.1 with
      | cons hd _ => exact arr_not_base _ hd
  · simp
    intro h
    have hc := sub_covers h
    obtain ⟨p,hp,hm⟩ := hc ⟨[base],0⟩ (by simp [label, paths, base, Path.prepend])
    simp [label, paths, base, Path.prepend] at hp
    rcases hp with rfl | rfl
    · cases hm.1
    · cases hm.1 with
      | cons hd _ => exact base_not_arr _ hd
  · simp; exact .refl _

def wild : Option Bool → Ty
  | none => base
  | some b => label b

theorem label_sub_wild (b : Bool) (p : Option Bool) :
    Sub (label b) (wild p) ↔ p = none ∨ p = some b := by
  cases p with
  | none => simp [wild, label_base]
  | some a => simp [wild, label_sub_label, eq_comm]

def patPath (p : Pattern) : Path := ⟨p.map wild, 0⟩
def bitPath (w : List Bool) : Path := ⟨w.map label, 0⟩

theorem match_pattern (p : Pattern) (w : List Bool) :
    DomainsLE (p.map wild) (w.map label) ↔ Fits p w := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨fun _ => trivial, fun _ => .nil⟩
    | cons b bs => constructor <;> intro h <;> cases h
  | cons a as ih =>
    cases w with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs =>
      constructor
      · intro h
        cases h with
        | cons h₁ h₂ => exact ⟨(label_sub_wild _ _).mp h₁, (ih _).mp h₂⟩
      · intro h
        exact .cons ((label_sub_wild _ _).mpr h.1) ((ih _).mpr h.2)

theorem pat_match_bit (p : Pattern) (w : List Bool) :
    PathLE (patPath p) (bitPath w) ↔ Fits p w := by
  simp [patPath, bitPath, PathLE, match_pattern]

/-- The source has no sharing: each clause is one arrow chain. -/
def clauseTy (p : Pattern) : Ty := chain (p.map wild) base

def source : List Pattern → Ty
  | [] => base
  | p :: ps => clauseTy p ∩ source ps

theorem paths_clause (p : Pattern) : paths (clauseTy p) = [patPath p] := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change paths (wild a ⇒ clauseTy as) = _
    rw [paths, ih]
    rfl

theorem source_match (ps : List Pattern) (w : List Bool) (hw : w ≠ []) :
    (∃ p ∈ paths (source ps), PathLE p (bitPath w)) ↔
    ∃ pat ∈ ps, Fits pat w := by
  induction ps with
  | nil =>
    constructor
    · rintro ⟨p,hp,hm⟩
      simp [source, paths, base] at hp
      subst p
      have hd := hm.1
      cases w with
      | nil => contradiction
      | cons b bs => cases hd
    · simp
  | cons a as ih =>
    constructor
    · rintro ⟨p,hp,hm⟩
      rcases List.mem_append.mp hp with h | h
      · rw [paths_clause] at h
        have he : p = patPath a := List.mem_singleton.mp h
        subst p
        exact ⟨a, by simp, (pat_match_bit _ _).mp hm⟩
      · obtain ⟨q,hq,hf⟩ := ih.mp ⟨p,h,hm⟩
        exact ⟨q, by simp [hq], hf⟩
    · rintro ⟨q,hq,hf⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨patPath q, List.mem_append_left _ (by simp [paths_clause]), (pat_match_bit _ _).mpr hf⟩
      · obtain ⟨p,hp,hm⟩ := ih.mpr ⟨q,hq,hf⟩
        exact ⟨p,List.mem_append_right _ hp,hm⟩

/-- An exponentially branching target whose shared representation is linear. -/
def target : Nat → Ty
  | 0 => base
  | n+1 => (label false ⇒ target n) ∩ (label true ⇒ target n)

theorem paths_target (n : Nat) :
    paths (target n) = (words (List.replicate n none)).map bitPath := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [target, paths, ih, List.replicate_succ, words, List.map_append, List.map_map]
    rfl

theorem coverage (ps : List Pattern) (n : Nat) (hn : 0 < n) :
    Sub (source ps) (target n) ↔
    ∀ w : List Bool, w.length = n → ∃ p ∈ ps, Fits p w := by
  rw [sub_iff_covers]
  unfold Covers
  rw [paths_target]
  constructor
  · intro h w hw
    have hw' := (words_fits _ _).mpr ((fits_all _ _).mpr hw)
    exact (source_match ps w (by intro e; simp [e] at hw; omega)).mp
      (h _ (List.mem_map.mpr ⟨w,hw',rfl⟩))
  · intro h q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    have hlen := (fits_all _ _).mp ((words_fits _ _).mp hw)
    exact (source_match ps w (by intro e; simp [e] at hlen; omega)).mpr (h w hlen)

/-- UNSAT reduces to subtyping with only the right input compressed. -/
theorem cnf_reduction (ps : List Pattern) (n : Nat) (hn : 0 < n)
    (wf : ∀ p ∈ ps, p.length = n) :
    Sub (source ps) (target n) ↔ CNFUnsat ps n := by
  rw [coverage _ _ hn]
  classical
  constructor
  · intro h w hw hall
    obtain ⟨p,hp,hf⟩ := h w hw
    exact ((fits_iff_falsifies p w ((wf p hp).trans hw.symm)).mp hf) (hall p hp)
  · intro h w hw
    apply Classical.byContradiction
    intro no
    apply h w hw
    intro p hp
    apply Classical.byContradiction
    intro hs
    apply no
    exact ⟨p,hp,(fits_iff_falsifies p w ((wf p hp).trans hw.symm)).mpr hs⟩

theorem reverse_arrow (s t : Ty) :
    Sub (t ⇒ base) (s ⇒ base) ↔ Sub s t := by
  constructor
  · intro h
    obtain ⟨p,hp,hm⟩ := sub_covers h ⟨[s],0⟩ (by simp [paths, base, Path.prepend])
    simp [paths, base, Path.prepend] at hp
    subst p
    cases hm.1 with
    | cons hd _ => exact hd
  · intro h
    exact .arr h (.refl _)

/-- UNSAT also reduces to subtyping with only the left input compressed. -/
theorem cnf_reduction_left (ps : List Pattern) (n : Nat) (hn : 0 < n)
    (wf : ∀ p ∈ ps, p.length = n) :
    Sub (target n ⇒ base) (source ps ⇒ base) ↔ CNFUnsat ps n := by
  rw [reverse_arrow, cnf_reduction _ _ hn wf]

def treeSize : Ty → Nat
  | .atom _ | .top => 1
  | .arr a b | .meet a b => 1 + treeSize a + treeSize b

theorem wild_size (a : Option Bool) : treeSize (wild a) ≤ 7 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

theorem clause_size (p : Pattern) : treeSize (clauseTy p) ≤ 8*p.length+1 := by
  induction p with
  | nil => decide
  | cons a as ih =>
    change 1 + treeSize (wild a) + treeSize (clauseTy as) ≤ 8*(as.length+1)+1
    have := wild_size a
    omega

theorem source_size (ps : List Pattern) (n : Nat)
    (wf : ∀ p ∈ ps, p.length = n) : treeSize (source ps) ≤ 1 + ps.length * (8*n+2) := by
  induction ps with
  | nil => simp [source, base, treeSize]
  | cons p ps ih =>
    have h₁ := clause_size p
    rw [wf p (by simp)] at h₁
    have h₂ := ih (fun p hp => wf p (by simp [hp]))
    change 1 + treeSize (clauseTy p) + treeSize (source ps) ≤ 1 + (ps.length+1)*(8*n+2)
    rw [Nat.add_mul]
    omega

def targetStep : List Instr :=
  [.atom 0, .arr 0 0, .meet 1 0, .arr 1 2, .meet 3 0, .arr 2 5, .arr 1 6, .meet 1 0]

def targetCode : Nat → List Instr
  | 0 => [.atom 0]
  | n+1 => targetCode n ++ targetStep

theorem target_code_size (n : Nat) : (targetCode n).length = 8*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [targetCode, targetStep, ih]; omega

theorem target_code_valid (n : Nat) : CodeValid (targetCode n) 0 := by
  induction n with
  | zero => simp [targetCode, CodeValid, Instr.valid]
  | succ n ih =>
    rw [targetCode, codeValid_append]
    refine ⟨ih, ?_⟩
    rw [target_code_size]
    simp [targetStep, CodeValid, Instr.valid] <;> omega

theorem target_code_eval (n : Nat) (st : List Ty) :
    ∃ tail, exec (targetCode n) st = target n :: tail := by
  induction n with
  | zero => exact ⟨st,rfl⟩
  | succ n ih =>
    obtain ⟨tail, ht⟩ := ih
    rw [targetCode, exec_append, ht]
    exact ⟨(label true ⇒ target n) :: (label false ⇒ target n) ::
      label true :: ((base ⇒ base) ⇒ base) :: label false :: (base ⇒ base) ::
      base :: target n :: tail, rfl⟩

theorem target_dag (n : Nat) :
    ∃ N : Nat, ∃ g : DAG N, ∃ r : Fin N,
      N = 8*n+1 ∧ g.unfold r = target n := by
  let c := targetCode n
  have hpos : 0 < c.length := by dsimp [c]; rw [target_code_size]; omega
  let g := Code.dag c (target_code_valid n)
  refine ⟨c.length, g, Code.root c hpos, target_code_size n, ?_⟩
  rw [Code.dag_root]
  obtain ⟨tail, h⟩ := target_code_eval n []
  change (exec (targetCode n) []).headD Ty.top = _
  rw [h]
  rfl

#print axioms cnf_reduction
#print axioms cnf_reduction_left
#print axioms source_size
#print axioms target_dag

end OneSided
end BCD

namespace BCD
namespace AtomicResult

/-- A fragment in which every arrow has the same atomic codomain. -/
def p : Ty := .atom 0
def F (x : Ty) : Ty := x ⇒ p

theorem F_contra (x y : Ty) : Sub (F x) (F y) ↔ Sub y x :=
  OneSided.reverse_arrow y x

theorem FF_cov (x y : Ty) : Sub (F (F x)) (F (F y)) ↔ Sub x y := by
  rw [F_contra, F_contra]

theorem meet_F (x y z : Ty) :
    Sub (F x ∩ F y) (F z) ↔ Sub z x ∨ Sub z y := by
  constructor
  · intro h
    obtain ⟨q,hq,hm⟩ := sub_covers h ⟨[z],0⟩ (by simp [F,p,paths,Path.prepend])
    simp [F,p,paths,Path.prepend] at hq
    rcases hq with rfl | rfl
    · cases hm.1 with
      | cons hd _ => exact Or.inl hd
    · cases hm.1 with
      | cons hd _ => exact Or.inr hd
  · rintro (hx | hy)
    · exact .trans (.meetL _ _) ((F_contra _ _).mpr hx)
    · exact .trans (.meetR _ _) ((F_contra _ _).mpr hy)

theorem sub_meet (x y z : Ty) : Sub x (y ∩ z) ↔ Sub x y ∧ Sub x z := by
  exact ⟨fun h => ⟨.trans h (.meetL _ _), .trans h (.meetR _ _)⟩,
    fun h => .meetI h.1 h.2⟩

def query : Nat → Ty
  | 0 => p
  | n+1 => F (F (query n))

def constTy (b : Bool) : Ty := if b then p else F p

theorem const_correct (b : Bool) : Sub (query 0) (constTy b) ↔ b = true := by
  cases b
  · simp [query, constTy, F, p]
    exact OneSided.base_not_arr _
  · simp [query, constTy]; exact .refl _

def liftTy (x : Ty) : Ty := F (F x)
def andTy (x y : Ty) : Ty := F (F x) ∩ F (F y)
def orTy (x y : Ty) : Ty := F (F x ∩ F y)

theorem lift_correct (d : Nat) (x : Ty) :
    Sub (query (d+1)) (liftTy x) ↔ Sub (query d) x := FF_cov _ _

theorem and_correct (d : Nat) (x y : Ty) :
    Sub (query (d+1)) (andTy x y) ↔ Sub (query d) x ∧ Sub (query d) y := by
  simp [query, andTy, sub_meet, FF_cov]

theorem or_correct (d : Nat) (x y : Ty) :
    Sub (query (d+1)) (orTy x y) ↔ Sub (query d) x ∨ Sub (query d) y := by
  simp [query, orTy, F_contra, meet_F]

/-- A layered monotone Boolean circuit, with arbitrary sharing of gates
    from the preceding layer. The indices encode exactly the wire endpoints. -/
inductive Gate (m : Nat) where
  | copy : Fin m → Gate m
  | and : Fin m → Fin m → Gate m
  | or : Fin m → Fin m → Gate m

inductive Circuit : Nat → Nat → Type where
  | inputs (m : Nat) : (Fin m → Bool) → Circuit 0 m
  | layer (prev : Circuit d m) (w : Fin n → Gate m) : Circuit (d+1) n

def Circuit.eval : Circuit d n → Fin n → Bool
  | .inputs _ v, i => v i
  | .layer prev w, i =>
    match w i with
    | .copy a => prev.eval a
    | .and a b => prev.eval a && prev.eval b
    | .or a b => prev.eval a || prev.eval b

def Circuit.encode : Circuit d n → Fin n → Ty
  | .inputs _ v, i => constTy (v i)
  | .layer prev w, i =>
    match w i with
    | .copy a => liftTy (prev.encode a)
    | .and a b => andTy (prev.encode a) (prev.encode b)
    | .or a b => orTy (prev.encode a) (prev.encode b)

theorem Circuit.correct (c : Circuit d n) (i : Fin n) :
    Sub (query d) (c.encode i) ↔ c.eval i = true := by
  induction c with
  | inputs m v => exact const_correct _
  | layer prev w ih =>
    simp only [Circuit.encode, Circuit.eval]
    cases w i with
    | copy a => rw [lift_correct, ih]
    | and a b => rw [and_correct, ih, ih, Bool.and_eq_true]
    | or a b => rw [or_correct, ih, ih, Bool.or_eq_true]

#print axioms Circuit.correct
end AtomicResult
end BCD

namespace BCD
namespace AtomicResult

/-- Perfect alternating Boolean trees: the parity determines the gate.
    The two leaf encodings have equal size and differ only at the root. -/
inductive AltTree : Nat → Type where
  | leaf : Bool → AltTree 0
  | node : AltTree d → AltTree d → AltTree (d+1)

def AltTree.eval : AltTree d → Bool
  | .leaf b => b
  | @AltTree.node d a b =>
    if d % 2 = 0 then a.eval || b.eval else a.eval && b.eval

def AltTree.encode : AltTree d → Ty
  | .leaf b => if b then p ∩ p else F p
  | .node a b => F a.encode ∩ F b.encode

def altQuery : Nat → Ty
  | 0 => p
  | d+1 => F (altQuery d)

def altJudgment (d : Nat) (x : Ty) : Prop :=
  if d % 2 = 0 then Sub (altQuery d) x else Sub x (altQuery d)

theorem AltTree.correct (t : AltTree d) : altJudgment d t.encode ↔ t.eval = true := by
  induction t with
  | leaf b =>
    cases b
    · simp [altJudgment, AltTree.encode, AltTree.eval, altQuery, F, p]
      exact OneSided.base_not_arr _
    · simp [altJudgment, AltTree.encode, AltTree.eval, altQuery, sub_meet]
      exact .refl _
  | @node d a b ha hb =>
    have hflip : (d+1)%2 = 0 ↔ ¬ d%2 = 0 := by omega
    by_cases hp : d%2 = 0
    · simp [altJudgment, hp] at ha hb
      have hn : ¬ (d+1)%2 = 0 := by omega
      simp [altJudgment, hp, hn, AltTree.encode, AltTree.eval, altQuery, meet_F, ha, hb]
    · simp [altJudgment, hp] at ha hb
      have hn : (d+1)%2 = 0 := by omega
      simp [altJudgment, hp, hn, AltTree.encode, AltTree.eval, altQuery, sub_meet, F_contra, ha, hb]

#print axioms AltTree.correct
end AtomicResult
end BCD

namespace BCD
namespace HeavyPath

/-- Abstract schedule for a dependency tree after heavy-child selection.
    Numbering is bottom-up. The light-depth budget decreases strictly
    across a light edge and does not increase along a heavy edge. -/
structure Schedule (N : Nat) where
  heavy : Fin N → Option (Fin N)
  light : Fin N → Fin N → Prop
  budget : Fin N → Nat
  heavy_lt : ∀ v w, heavy v = some w → w.val < v.val
  heavy_budget : ∀ v w, heavy v = some w → budget w ≤ budget v
  light_budget : ∀ v w, light v w → budget w < budget v
  gate : Fin N → Bool → (Fin N → Bool) → Bool
  local_congr : ∀ v b a c, (∀ w, light v w → a w = c w) →
    gate v b a = gate v b c

def heavyInput (s : Schedule N) (values : Fin N → Bool) (v : Fin N) : Bool :=
  match s.heavy v with
  | none => false
  | some w => values w

/-- One evaluation round holds the old light inputs fixed and composes
    the unary functions along all heavy chains. -/
def round (s : Schedule N) (old : Fin N → Bool) (v : Fin N) : Bool :=
  s.gate v (match _hv : s.heavy v with
    | none => false
    | some w => round s old w) old
termination_by v.val
decreasing_by exact s.heavy_lt v w _hv

def Exact (s : Schedule N) (actual : Fin N → Bool) : Prop :=
  ∀ v, actual v = s.gate v (heavyInput s actual v) actual

theorem round_correct (s : Schedule N) (old actual : Fin N → Bool)
    (ha : Exact s actual) (k : Nat)
    (ho : ∀ v, s.budget v < k → old v = actual v)
    (v : Fin N) (hv : s.budget v ≤ k) :
    round s old v = actual v := by
  have hc : ∀ w, s.light v w → old w = actual w := by
    intro w hw
    exact ho w (Nat.lt_of_lt_of_le (s.light_budget v w hw) hv)
  rw [round, s.local_congr v _ old actual hc, ha v]
  unfold heavyInput
  split
  · next h => rw [h]
  · next w h =>
    simp only [h]
    rw [round_correct s old actual ha k ho w
      (Nat.le_trans (s.heavy_budget v w h) hv)]
termination_by v.val
decreasing_by apply s.heavy_lt; assumption

def iterate (s : Schedule N) (initial : Fin N → Bool) : Nat → Fin N → Bool
  | 0 => initial
  | k+1 => round s (iterate s initial k)

/-- After k rounds, all nodes of light-depth budget smaller than k
    have their exact values, regardless of initialization. -/
theorem schedule_correct (s : Schedule N) (initial actual : Fin N → Bool)
    (ha : Exact s actual) (k : Nat) :
    ∀ v, s.budget v < k → iterate s initial k v = actual v := by
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv
    exact round_correct s (iterate s initial k) actual ha k ih v (by omega)

/-- A monotone unary Boolean transfer is represented by its two values.
    The first non-identity transfer in the list determines the output.
    The empty suffix uses false, as in the paper's schedule. -/
structure Transfer where
  lo : Bool
  hi : Bool
  mono : lo = true → hi = true

def Transfer.apply (f : Transfer) (x : Bool) : Bool := if x then f.hi else f.lo

def Transfer.identity (f : Transfer) : Bool := !f.lo && f.hi

def Transfer.one (f : Transfer) : Bool := f.lo && f.hi

def firstOne : List Transfer → Bool
  | [] => false
  | f :: fs => f.one || (f.identity && firstOne fs)

theorem transfer_composition (fs : List Transfer) :
    fs.foldr Transfer.apply false = firstOne fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.foldr_cons, ih]
    rcases f with ⟨lo, hi, hm⟩
    cases lo <;> cases hi <;> simp_all [Transfer.apply, Transfer.one, Transfer.identity, firstOne]

#print axioms schedule_correct
#print axioms transfer_composition
end HeavyPath
end BCD
