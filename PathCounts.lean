import BCD

namespace BCD
namespace PathCounts

def domainsB (ok : Fin n → Fin n → Bool) : List (Fin n) → List (Fin n) → Bool
  | [], [] => true
  | a::as, b::bs => ok b a && domainsB ok as bs
  | _, _ => false

theorem domainsB_iff (ok : Fin n → Fin n → Bool) (as bs : List (Fin n)) :
    domainsB ok as bs = true ↔ RelDomains (fun b a => ok b a = true) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [domainsB]
  | cons a as ih => cases bs <;> simp [domainsB,ih]

def matchesB (ok : Fin n → Fin n → Bool) (p q : GPath n) : Bool :=
  domainsB ok p.domains q.domains && (p.result == q.result)

theorem matchesB_iff (ok : Fin n → Fin n → Bool) (p q : GPath n) :
    matchesB ok p q = true ↔ p.matches (fun b a => ok b a = true) q := by
  simp [matchesB,GPath.matches,domainsB_iff]

/-- The arithmetic counterpart of the Boolean path matcher. Counts meet
    branch occurrences with multiplicity. A table by vertex and suffix
    position implements this recurrence without unfolding the input. -/
def matchCount (g : DAG n) (ok : Fin n → Fin n → Bool)
    (i : Fin n) (ds : List (Fin n)) (a : Nat) : Nat :=
  match _h : g.node i with
  | .atom b => if ds.isEmpty && (b == a) then 1 else 0
  | .top => 0
  | .meet l r => matchCount g ok l ds a + matchCount g ok r ds a
  | .arr l r => match ds with
    | [] => 0
    | d::rest => if ok d l then matchCount g ok r rest a else 0
termination_by i.val
decreasing_by
  all_goals
    have hh := g.descending i
    rw [_h] at hh
    first | exact hh.1 | exact hh.2

theorem count_eq (g : DAG n) (ok : Fin n → Fin n → Bool)
    (i : Fin n) (ds : List (Fin n)) (a : Nat) :
    matchCount g ok i ds a = (g.paths i).countP (fun p => matchesB ok p ⟨ds,a⟩) := by
  rw [matchCount.eq_def,DAG.paths.eq_def]
  split <;> rename_i h <;> rw [h]
  · rename_i b
    cases ds <;> simp [matchesB,domainsB]
  · rfl
  · rename_i l r
    rw [List.countP_append,count_eq g ok l ds a,count_eq g ok r ds a]
  · rename_i l r
    cases ds with
    | nil =>
      simp [List.countP_map,Function.comp_def,matchesB,GPath.prepend,domainsB]
    | cons d rest =>
      cases hb : ok d l with
      | false => simp [List.countP_map,Function.comp_def,matchesB,GPath.prepend,domainsB,hb]
      | true =>
        simp only [hb,ite_true]
        rw [count_eq g ok r rest a]
        simp [List.countP_map,Function.comp_def,matchesB,GPath.prepend,domainsB,hb]
termination_by i.val
decreasing_by
  all_goals
    have hh := g.descending i
    simp_all

theorem count_pos_iff (g : DAG n) (ok : Fin n → Fin n → Bool)
    (i : Fin n) (ds : List (Fin n)) (a : Nat) :
    0 < matchCount g ok i ds a ↔ g.matchB ok i ds a = true := by
  rw [matchCount.eq_def,DAG.matchB.eq_def]
  split <;> rename_i h <;> rw [h]
  · rename_i b
    cases hb : ds.isEmpty && (b == a) <;> simp [hb]
  · simp
  · rename_i l r
    rw [Bool.or_eq_true,← count_pos_iff g ok l ds a,← count_pos_iff g ok r ds a]
    omega
  · rename_i l r
    cases ds with
    | nil => simp
    | cons d rest =>
      cases hb : ok d l <;> simp [hb,count_pos_iff g ok r rest a]
termination_by i.val
decreasing_by
  all_goals
    have hh := g.descending i
    simp_all

/-- A polynomial that vanishes exactly on the positive allowed counts 1..k. -/
def vanish : Nat → Nat → Int
  | 0, _ => 1
  | k+1, x => (Int.ofNat x - Int.ofNat (k+1)) * vanish k x

theorem vanish_zero (k x : Nat) (h : 0 < x) (hx : x ≤ k) : vanish k x = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : x = k+1
    · simp [vanish,he]
    · have hle : x ≤ k := by omega
      simp [vanish,ih hle]

theorem vanish_at_zero_ne (k : Nat) : vanish k 0 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hh : (Int.ofNat 0 - Int.ofNat (k+1)) ≠ 0 := by simp; omega
    exact Int.mul_ne_zero hh ih

theorem vanish_sum (k : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ k) :
    (xs.map (vanish k)).sum = vanish k 0 * Int.ofNat (xs.countP (fun x => x == 0)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (by simp [hy]))
    by_cases he : x = 0
    · subst x
      simp [hh,Int.mul_add,Int.add_comm]
    · have hp : 0 < x := by omega
      simp [he,vanish_zero k x hp hx,hh]

theorem vanish_sum_zero_iff (k : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ k) :
    (xs.map (vanish k)).sum = 0 ↔ ∀ x ∈ xs, x ≠ 0 := by
  rw [vanish_sum _ _ h]
  constructor
  · intro he
    have hc : xs.countP (fun x => x == 0) = 0 := by
      have hz := (Int.mul_eq_zero.mp he).resolve_left (vanish_at_zero_ne k)
      exact Int.ofNat_eq_zero.mp hz
    intro x hx
    have hh := (List.countP_eq_zero.mp hc) x hx
    simpa using hh
  · intro hne
    have hc : xs.countP (fun x => x == 0) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      simpa using hne x hx
    simp [hc]

/-- An exact finite moment test for the promise that each count is at most k.
    Over nonnegative integers the falling factorial is nonnegative. -/
def falling : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, x => (x-k) * falling k x

theorem falling_pos (k x : Nat) : 0 < falling (k+1) x ↔ k < x := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    change 0 < (x-(k+1)) * falling (k+1) x ↔ k+1 < x
    constructor
    · intro h
      have hn : x-(k+1) ≠ 0 := by
        intro he
        simp [he] at h
      omega
    · intro h
      exact Nat.mul_pos (by omega) (ih.mpr (by omega))

theorem falling_zero (k x : Nat) : falling (k+1) x = 0 ↔ x ≤ k := by
  have hp := falling_pos k x
  omega

theorem falling_sum_zero (k : Nat) (xs : List Nat) :
    (xs.map (falling (k+1))).sum = 0 ↔ ∀ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [Nat.add_eq_zero_iff,falling_zero,ih]

#print axioms count_eq
#print axioms count_pos_iff
#print axioms vanish_sum_zero_iff
#print axioms falling_sum_zero
end PathCounts
end BCD

namespace BCD
namespace MinCost

/-- A local factored match formula. A child leaf is a comparison that is
    optimistically allowed for free, or can be blocked by a negative
    subcertificate of the specified cost. None means it cannot be blocked.
    Each occurrence is independent; the paper proves the required disjointness
    of child subcertificate sets for explicit syntax trees. -/
inductive Formula where
  | const : Bool → Formula
  | child : Option Nat → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula

inductive Eval : Formula → Bool → Nat → Prop where
  | const (b : Bool) : Eval (.const b) b 0
  | allow (cost : Option Nat) : Eval (.child cost) true 0
  | block (cost : Nat) : Eval (.child (some cost)) false cost
  | and : Eval a x i → Eval b y j → Eval (.and a b) (x && y) (i+j)
  | or : Eval a x i → Eval b y j → Eval (.or a b) (x || y) (i+j)

def plus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

def cheaper : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

def optimum : Formula → Option Nat
  | .const true => none
  | .const false => some 0
  | .child cost => cost
  | .and a b => cheaper (optimum a) (optimum b)
  | .or a b => plus (optimum a) (optimum b)

theorem default_eval (f : Formula) : ∃ b, Eval f b 0 := by
  induction f with
  | const b => exact ⟨b,.const b⟩
  | child c => exact ⟨true,.allow c⟩
  | and a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x && y, .and hx hy⟩
  | or a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x || y, .or hx hy⟩

theorem and_false_left (h : Eval a false k) (b : Formula) : Eval (.and a b) false k := by
  obtain ⟨v,hv⟩ := default_eval b
  simpa using Eval.and h hv

theorem and_false_right (a : Formula) (h : Eval b false k) : Eval (.and a b) false k := by
  obtain ⟨v,hv⟩ := default_eval a
  simpa using Eval.and hv h

/-- Every finite optimum is attainable. -/
theorem optimum_sound (f : Formula) (k : Nat) (h : optimum f = some k) :
    Eval f false k := by
  induction f generalizing k with
  | const b =>
    cases b
    · simp [optimum] at h
      subst k
      exact .const false
    · simp [optimum] at h
  | child c =>
    change c = some k at h
    subst c
    exact .block k
  | and a b ha hb =>
    cases h₁ : optimum a <;> cases h₂ : optimum b <;> simp [optimum,cheaper,h₁,h₂] at h
    · rename_i j
      subst k
      exact and_false_right a (hb j h₂)
    · rename_i i
      subst k
      exact and_false_left (ha i h₁) b
    · rename_i i j
      subst k
      by_cases he : i ≤ j
      · rw [Nat.min_eq_left he]
        exact and_false_left (ha i h₁) b
      · rw [Nat.min_eq_right (by omega)]
        exact and_false_right a (hb j h₂)
  | or a b ha hb =>
    cases h₁ : optimum a <;> cases h₂ : optimum b <;> simp [optimum,plus,h₁,h₂] at h
    rename_i i j
    subst k
    exact .or (ha i h₁) (hb j h₂)

theorem cheaper_left (a b : Option Nat) (k : Nat) (h : a = some k) :
    ∃ j, cheaper a b = some j ∧ j ≤ k := by
  subst a
  cases b with
  | none => exact ⟨k,rfl,Nat.le_refl _⟩
  | some b => exact ⟨min k b,rfl,Nat.min_le_left _ _⟩

theorem cheaper_right (a b : Option Nat) (k : Nat) (h : b = some k) :
    ∃ j, cheaper a b = some j ∧ j ≤ k := by
  subst b
  cases a with
  | none => exact ⟨k,rfl,Nat.le_refl _⟩
  | some a => exact ⟨min a k,rfl,Nat.min_le_right _ _⟩

/-- Any false evaluation costs at least the optimum. In particular,
    a none result is equivalent to impossibility of falsification. -/
theorem optimum_lower (h : Eval f v k) :
    v = false → ∃ j, optimum f = some j ∧ j ≤ k := by
  induction h with
  | const b =>
    intro he
    subst b
    exact ⟨0,rfl,Nat.le_refl _⟩
  | allow c => simp
  | block c => intro _; exact ⟨c,rfl,Nat.le_refl _⟩
  | @and a x i b y j ha hb ih₁ ih₂ =>
    intro he
    cases x
    · obtain ⟨k,hk,hle⟩ := ih₁ rfl
      obtain ⟨l,hl,hlk⟩ := cheaper_left (optimum a) (optimum b) k hk
      exact ⟨l,hl,by omega⟩
    · have hy : y = false := by simpa using he
      obtain ⟨k,hk,hle⟩ := ih₂ hy
      obtain ⟨l,hl,hlk⟩ := cheaper_right (optimum a) (optimum b) k hk
      exact ⟨l,hl,by omega⟩
  | @or a x i b y j ha hb ih₁ ih₂ =>
    intro he
    have hx : x = false ∧ y = false := by simpa using he
    obtain ⟨k,hk,hle⟩ := ih₁ hx.1
    obtain ⟨l,hl,hlj⟩ := ih₂ hx.2
    exact ⟨k+l,by simp [optimum,plus,hk,hl],by omega⟩

theorem optimum_exact (f : Formula) (k : Nat) :
    optimum f = some k ↔ Eval f false k ∧ ∀ j, Eval f false j → k ≤ j := by
  constructor
  · intro h
    refine ⟨optimum_sound f k h,?_⟩
    intro j hj
    obtain ⟨l,hl,hbound⟩ := optimum_lower hj rfl
    rw [h] at hl
    cases hl
    exact hbound
  · rintro ⟨hk,hmin⟩
    obtain ⟨l,hl,hbound⟩ := optimum_lower hk rfl
    have hh := hmin l (optimum_sound f l hl)
    have he : l = k := by omega
    rwa [he] at hl

#print axioms optimum_exact
end MinCost
end BCD
