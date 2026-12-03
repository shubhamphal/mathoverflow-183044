module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

namespace Mathoverflow183044

/-- An `n`-ary implicit operation on finite monoids (Reiterman 1982; Almeida 1994). -/
structure ImplicitOp (n : ℕ) where
  /-- Evaluation of the implicit operation on a finite monoid `M` at a tuple `Fin n → M`. -/
  eval : ∀ (M : Type) [Monoid M] [Finite M], (Fin n → M) → M
  /-- Naturality with respect to every monoid homomorphism between finite monoids. -/
  map_hom : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N) (a : Fin n → M),
    f (eval M a) = eval N (f ∘ a)

/-- Pointwise multiplication of `n`-ary implicit operations. -/
def ImplicitOp.mulOp {n : ℕ} (u v : ImplicitOp n) : ImplicitOp n where
  eval M _ _ a := u.eval M a * v.eval M a
  map_hom f a := (map_mul f _ _).trans (congrArg₂ (· * ·) (u.map_hom f a) (v.map_hom f a))

/-- The constant identity `n`-ary implicit operation. -/
def ImplicitOp.oneOp (n : ℕ) : ImplicitOp n where
  eval _ _ _ _ := 1
  map_hom f _ := map_one f

/-- The `i`-th coordinate projection as an `n`-ary implicit operation. -/
def ImplicitOp.proj {n : ℕ} (i : Fin n) : ImplicitOp n where
  eval _ _ _ a := a i
  map_hom _ _ := rfl

/-- Composition of a unary implicit operation with an `n`-ary implicit operation. -/
def ImplicitOp.compUnary {n : ℕ} (u : ImplicitOp 1) (v : ImplicitOp n) : ImplicitOp n where
  eval M _ _ a := u.eval M (fun _ => v.eval M a)
  map_hom f a := (u.map_hom f _).trans (congrArg (u.eval _) (funext fun _ => v.map_hom f a))

/-- Finite product of a list of `n`-ary implicit operations. -/
def ImplicitOp.listProd {n : ℕ} : List (ImplicitOp n) → ImplicitOp n
  | [] => ImplicitOp.oneOp n
  | u :: us => u.mulOp (ImplicitOp.listProd us)

/-- A finite word `List (Fin n)` viewed as an explicit `n`-ary implicit operation. -/
def ImplicitOp.ofWord {n : ℕ} (w : List (Fin n)) : ImplicitOp n where
  eval _ _ _ a := (w.map a).prod
  map_hom f a := (map_list_prod f (w.map a)).trans (congrArg List.prod List.map_map)

/-- A pseudoidentity for finite monoids: a pair of implicit operations of a common finite arity. -/
structure Pseudoidentity where
  /-- Number of variables of the pseudoidentity. -/
  arity : ℕ
  /-- Left-hand implicit operation. -/
  lhs : ImplicitOp arity
  /-- Right-hand implicit operation. -/
  rhs : ImplicitOp arity

/-- A finite monoid `M` satisfies a pseudoidentity `p` when `p.lhs` and `p.rhs` agree on `M`. -/
def Pseudoidentity.Holds (p : Pseudoidentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a : Fin
  p.arity → M, p.lhs.eval M a = p.rhs.eval M a

/-- A pseudovariety of finite monoids. -/
structure MonoidPseudovariety where
  /-- Membership predicate on finite monoids in `Type`. -/
  Mem : ∀ (M : Type) [Monoid M] [Finite M], Prop
  /-- The one-element monoid lies in the pseudovariety. -/
  unit_mem : Mem PUnit
  /-- Closure under injective monoid homomorphisms (submonoids and isomorphic copies). -/
  submonoid_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
    Function.Injective f → Mem N → Mem M
  /-- Closure under surjective monoid homomorphisms (quotients). -/
  quotient_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
    Function.Surjective f → Mem M → Mem N
  /-- Closure under binary direct products. -/
  prod_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N], Mem M → Mem N → Mem (M × N)

/-- A pseudoidentity `p` holds throughout a pseudovariety `W`. -/
def MonoidPseudovariety.Satisfies (W : MonoidPseudovariety) (p : Pseudoidentity) : Prop := ∀ (M :
  Type) [Monoid M] [Finite M], W.Mem M → p.Holds M

/-- Inclusion of pseudovarieties: `W` is a subpseudovariety of `V`. -/
def MonoidPseudovariety.IsSub (W V : MonoidPseudovariety) : Prop := ∀ (M : Type) [Monoid M] [Finite
  M], W.Mem M → V.Mem M

/-- The type of all subpseudovarieties of a given monoid pseudovariety `V`. -/
def Subpseudovariety (V : MonoidPseudovariety) : Type 1 := {W : MonoidPseudovariety // W.IsSub V}

/-- A pseudovariety `W` of finite monoids is finitely based if there is a finite set `B` of
pseudoidentities defining `W` among all finite monoids. -/
def MonoidPseudovariety.IsFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B : Finset
  Pseudoidentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B, p.Holds M

/-- Lee's defining pair of monoid identities `(*)` from MathOverflow 183044. -/
def SatisfiesStar (M : Type*) [Monoid M] : Prop := (∀ x h y t : M, x * h * x * y * t * y = x * h * y
  * x * t * y) ∧ (∀ x h y t : M, x * h * y * t * x * y = x * h * y * t * y * x)

/-- A finite monoid `M` is aperiodic if every element `x` satisfies `x^n = x^(n+1)` for some `n`. -/
def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop := ∀ x : M, ∃ n : ℕ, x ^ n = x ^ (n + 1)

/-- The pseudovariety `V_fin` of all finite monoids satisfying `(*)`. -/
def leePseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M
  unit_mem := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  submonoid_mem f hf hN :=
    let m5 (a b c d e g : _) := (map_mul f (a * b * c * d * e) g).trans
      (congrArg (· * f g) ((map_mul f (a * b * c * d) e).trans (congrArg (· * f e) ((map_mul f (a *
        b * c) d).trans (congrArg (· * f d) ((map_mul f (a * b) c).trans (congrArg (· * f c)
        (map_mul f a b))))))))
    ⟨fun x h y t => hf ((m5 x h x y t y).trans ((hN.1 _ _ _ _).trans (m5 x h y x t y).symm)), fun x
      h y t => hf ((m5 x h y t x y).trans ((hN.2 _ _ _ _).trans (m5 x h y t y x).symm))⟩
  quotient_mem f hf hM :=
    let m5 (a b c d e g : _) := (map_mul f (a * b * c * d * e) g).trans
      (congrArg (· * f g) ((map_mul f (a * b * c * d) e).trans (congrArg (· * f e) ((map_mul f (a *
        b * c) d).trans (congrArg (· * f d) ((map_mul f (a * b) c).trans (congrArg (· * f c)
        (map_mul f a b))))))))
    ⟨fun x h y t => let ⟨x', hx⟩ := hf x; let ⟨h', hh⟩ := hf h; let ⟨y', hy⟩ := hf y
      let ⟨t', ht⟩ := hf t; hx ▸ hh ▸ hy ▸ ht ▸ (m5 x' h' x' y' t' y').symm.trans
        ((congrArg f (hM.1 x' h' y' t')).trans (m5 x' h' y' x' t' y')),
     fun x h y t => let ⟨x', hx⟩ := hf x; let ⟨h', hh⟩ := hf h; let ⟨y', hy⟩ := hf y
      let ⟨t', ht⟩ := hf t; hx ▸ hh ▸ hy ▸ ht ▸ (m5 x' h' y' t' x' y').symm.trans
        ((congrArg f (hM.2 x' h' y' t')).trans (m5 x' h' y' t' y' x'))⟩
  prod_mem hM hN := ⟨fun x h y t => Prod.ext (hM.1 x.1 h.1 y.1 t.1) (hN.1 x.2 h.2 y.2 t.2), fun x h
    y t => Prod.ext (hM.2 x.1 h.1 y.1 t.1) (hN.2 x.2 h.2 y.2 t.2)⟩

/-- The aperiodic subpseudovariety `V_fin ∩ Ap` of all finite aperiodic monoids satisfying `(*)`. -/
def leeAperiodicPseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M
  unit_mem := ⟨leePseudovariety.unit_mem, fun _ => ⟨0, rfl⟩⟩
  submonoid_mem f hf hN :=
    ⟨leePseudovariety.submonoid_mem f hf hN.1, fun x => let ⟨n, hn⟩ := hN.2 (f x)
      ⟨n, hf ((map_pow f x n).trans (hn.trans (map_pow f x (n + 1)).symm))⟩⟩
  quotient_mem f hf hM := ⟨leePseudovariety.quotient_mem f hf hM.1, fun y =>
      let ⟨x, hx⟩ := hf y; let ⟨n, hn⟩ := hM.2 x
      ⟨n, hx ▸ (map_pow f x n).symm.trans ((congrArg f hn).trans (map_pow f x (n + 1)))⟩⟩
  prod_mem hM hN :=
    let rec stp {T : Type} [Monoid T] (z : T) {a : ℕ} (h : z ^ a = z ^ (a + 1)) :
        ∀ d : ℕ, z ^ (a + d) = z ^ (a + d + 1)
      | 0 => h
      | d + 1 => (pow_succ z (a + d)).trans
          ((congrArg (· * z) (stp z h d)).trans (pow_succ z (a + d + 1)).symm)
    ⟨leePseudovariety.prod_mem hM.1 hN.1, fun x =>
      let ⟨m, hm⟩ := hM.2 x.1; let ⟨n, hn⟩ := hN.2 x.2
      ⟨m + n, Prod.ext (stp x.1 hm n) (add_comm n m ▸ stp x.2 hn m)⟩⟩

/-- An ordinary monoid identity over a finite variable set `Fin arity`. -/
structure MonoidIdentity where
  /-- Number of variables. -/
  arity : ℕ
  /-- Left-hand word. -/
  lhs : List (Fin arity)
  /-- Right-hand word. -/
  rhs : List (Fin arity)

/-- Satisfaction of an ordinary monoid identity `p` in an arbitrary monoid `M`. -/
def MonoidIdentity.Holds (p : MonoidIdentity) (M : Type*) [Monoid M] : Prop := ∀ a : Fin p.arity →
  M, (p.lhs.map a).prod = (p.rhs.map a).prod

/-- An ordinary monoid identity viewed as a pseudoidentity on finite monoids. -/
def MonoidIdentity.toPseudoidentity (p : MonoidIdentity) : Pseudoidentity where
  arity := p.arity
  lhs := ImplicitOp.ofWord p.lhs
  rhs := ImplicitOp.ofWord p.rhs

/-- The first defining identity `x h x y t y = x h y x t y` of `(*)`. -/
def starIdentity1 : MonoidIdentity where
  arity := 4
  lhs := [0, 1, 0, 2, 3, 2]
  rhs := [0, 1, 2, 0, 3, 2]

/-- The second defining identity `x h y t x y = x h y t y x` of `(*)`. -/
def starIdentity2 : MonoidIdentity where
  arity := 4
  lhs := [0, 1, 2, 3, 0, 2]
  rhs := [0, 1, 2, 3, 2, 0]

/-- The commutativity identity `x y = y x`. -/
def commIdentity : MonoidIdentity where
  arity := 2
  lhs := [0, 1]
  rhs := [1, 0]

/-- Generalized subword embedding on `List α` induced by a relation `r : α → α → Prop`. -/
inductive SubwordRel {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  | nil : ∀ l, SubwordRel r [] l
  | skip {a : α} {l₁ l₂ : List α} : SubwordRel r l₁ l₂ → SubwordRel r l₁ (a :: l₂)
  | cons {a b : α} {l₁ l₂ : List α} : r a b → SubwordRel r l₁ l₂ → SubwordRel r (a :: l₁) (b :: l₂)

theorem higman_subwordRel {α : Type*} {r : α → α → Prop} [IsPreorder α r] (hr : WellQuasiOrdered r)
  : WellQuasiOrdered (SubwordRel r) := by
  sorry

theorem reiterman_iff (W : MonoidPseudovariety) (M : Type) [Monoid M] [Finite M] : W.Mem M ↔ ∀ p :
  Pseudoidentity, W.Satisfies p → p.Holds M := by
  sorry

/-- A profinite integer `α ∈ ℤ̂ = lim_{← d > 0} ℤ/dℤ`. -/
structure ProfiniteInt where
  /-- Residue modulo `d` for each positive integer `d`. -/
  res : ∀ (d : ℕ), 0 < d → ZMod d
  /-- Compatibility under `d₁ ∣ d₂`. -/
  compat : ∀ {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h : d₁ ∣ d₂), ZMod.castHom h (ZMod d₁) (res
    d₂ hd₂) = res d₁ hd₁

instance : Zero ProfiniteInt where
  zero := ⟨fun _ _ => 0, fun _ _ _ => map_zero _⟩

instance : One ProfiniteInt where
  one := ⟨fun _ _ => 1, fun _ _ _ => map_one _⟩

instance : Add ProfiniteInt where
  add α β := ⟨fun d hd => α.res d hd + β.res d hd, fun hd₁ hd₂ h => (map_add _ _ _).trans (congrArg₂
    (· + ·) (α.compat hd₁ hd₂ h) (β.compat hd₁ hd₂ h))⟩

instance : Neg ProfiniteInt where
  neg α := ⟨fun d hd => -α.res d hd, fun hd₁ hd₂ h => (map_neg _ _).trans (congrArg Neg.neg
    (α.compat hd₁ hd₂ h))⟩

instance : Sub ProfiniteInt where
  sub α β := α + (-β)

instance : Mul ProfiniteInt where
  mul α β := ⟨fun d hd => α.res d hd * β.res d hd, fun hd₁ hd₂ h => (map_mul _ _ _).trans (congrArg₂
    (· * ·) (α.compat hd₁ hd₂ h) (β.compat hd₁ hd₂ h))⟩

/-- Canonical embedding `ℤ → ℤ̂`. -/
def ProfiniteInt.ofInt (c : ℤ) : ProfiniteInt where
  res d _ := (c : ZMod d)
  compat _ _ _ := map_intCast _ c

instance : CommRing ProfiniteInt :=
  let eq {u v : ProfiniteInt} (h : ∀ d hd, u.res d hd = v.res d hd) : u = v :=
    match u, v, funext fun d => funext (h d) with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { add_assoc _ _ _ := eq fun _ _ => add_assoc _ _ _
    zero_add _ := eq fun _ _ => zero_add _
    add_zero _ := eq fun _ _ => add_zero _
    add_comm _ _ := eq fun _ _ => add_comm _ _
    neg_add_cancel _ := eq fun _ _ => neg_add_cancel _
    sub_eq_add_neg _ _ := rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc _ _ _ := eq fun _ _ => mul_assoc _ _ _
    one_mul _ := eq fun _ _ => one_mul _
    mul_one _ := eq fun _ _ => mul_one _
    mul_comm _ _ := eq fun _ _ => mul_comm _ _
    left_distrib _ _ _ := eq fun _ _ => left_distrib _ _ _
    right_distrib _ _ _ := eq fun _ _ => right_distrib _ _ _
    zero_mul _ := eq fun _ _ => zero_mul _
    mul_zero _ := eq fun _ _ => mul_zero _
    natCast n := ⟨fun _ _ => (n : ZMod _), fun _ _ _ => map_natCast _ n⟩
    natCast_zero := eq fun _ _ => Nat.cast_zero
    natCast_succ n := eq fun _ _ => Nat.cast_succ n
    intCast := ProfiniteInt.ofInt
    intCast_ofNat n := eq fun _ _ => Int.cast_natCast n
    intCast_negSucc n := eq fun _ _ => Int.cast_negSucc n }

/-- Divisibility of a profinite integer `α` by a positive integer `d`: `α.res d hd = 0`. -/
def ProfiniteInt.DvdBy (d : ℕ) (α : ProfiniteInt) : Prop := ∀ hd : 0 < d, α.res d hd = 0

/-- The minimal eventual period of an element `x` of a finite monoid `M`. -/
noncomputable def elemPeriod {M : Type*} [Monoid M] [Finite M] (x : M) : ℕ := sInf {p : ℕ | 0 < p ∧
  ∃ I : ℕ, ∀ k ≥ I, x ^ (k + p) = x ^ k}

/-- Evaluation `x^{ω + α}` of a profinite integer `α ∈ ℤ̂` on an element `x` of a finite monoid. -/
noncomputable def omegaPow {M : Type*} [Monoid M] [Finite M] (α : ProfiniteInt) (x : M) : M :=
  let d := elemPeriod x
  let I := sInf {I : ℕ | ∀ k ≥ I, x ^ (k + d) = x ^ k}
  x ^ ((I + 1) * d + (if hd : 0 < d then (α.res d hd).val else 0))

/-- The unary implicit operation `x ↦ x^{ω + α}` associated with `α ∈ ℤ̂`. -/
noncomputable def omegaAddOp (α : ProfiniteInt) : ImplicitOp 1 :=
  open scoped Classical in
  if h : ∃ u : ImplicitOp 1, ∀ (M : Type) [Monoid M] [Finite M] (a : Fin 1 → M), u.eval M a =
    omegaPow α (a 0) then h.choose else ImplicitOp.oneOp 1

/-- The group pseudoidentity `x^ω = 1`. -/
noncomputable def groupPseudoidentity : Pseudoidentity where
  arity := 1
  lhs := omegaAddOp 0
  rhs := ImplicitOp.oneOp 1

/-- The unary period pseudoidentity `x^{ω + γ} = x^ω` (`γ ∈ ℤ̂`). -/
noncomputable def periodPseudoidentity (γ : ProfiniteInt) : Pseudoidentity where
  arity := 1
  lhs := omegaAddOp γ
  rhs := omegaAddOp 0

/-- The two-variable group-centrality pseudoidentity `x^{ω + γ} h x^ω = x^ω h x^{ω + γ}`. -/
noncomputable def centralPseudoidentity (γ : ProfiniteInt) : Pseudoidentity where
  arity := 2
  lhs := ((omegaAddOp γ).compUnary (ImplicitOp.proj 0)).mulOp ((ImplicitOp.proj 1).mulOp
    ((omegaAddOp 0).compUnary (ImplicitOp.proj 0)))
  rhs := ((omegaAddOp 0).compUnary (ImplicitOp.proj 0)).mulOp ((ImplicitOp.proj 1).mulOp
    ((omegaAddOp γ).compUnary (ImplicitOp.proj 0)))

theorem exists_principal_period (W : MonoidPseudovariety) : ∃ γ₀ : ProfiniteInt, W.Satisfies
  (periodPseudoidentity γ₀) ∧ ∀ γ : ProfiniteInt, W.Satisfies (periodPseudoidentity γ) → ∀ (M :
  Type) [Monoid M] [Finite M], (periodPseudoidentity γ₀).Holds M → (periodPseudoidentity γ).Holds M
  := by
  sorry

theorem exists_principal_central (W : MonoidPseudovariety) : ∃ γ₁ : ProfiniteInt, W.Satisfies
  (centralPseudoidentity γ₁) ∧ ∀ γ : ProfiniteInt, W.Satisfies (centralPseudoidentity γ) → ∀ (M :
  Type) [Monoid M] [Finite M], (centralPseudoidentity γ₁).Holds M → (centralPseudoidentity γ).Holds
  M := by
  sorry

/-- Generalized exponents `ℕ ⊔ (ω + ℤ̂)` classifying unary implicit operations on finite monoids. -/
inductive ProfiniteExp : Type
  | fin : ℕ → ProfiniteExp
  | inf : ProfiniteInt → ProfiniteExp

/-- Evaluation `x^E` of a generalized exponent `E ∈ ℕ ⊔ (ω + ℤ̂)` on `x : M`. -/
noncomputable def ProfiniteExp.eval {M : Type*} [Monoid M] [Finite M] : ProfiniteExp → M → M
  | .fin n, x => x ^ n
  | .inf α, x => omegaPow α x

/-- Projection `ρ : ℕ ⊔ (ω + ℤ̂) → ℤ̂` recording the underlying profinite integer residue. -/
def ProfiniteExp.rho : ProfiniteExp → ProfiniteInt
  | .fin n => (n : ProfiniteInt)
  | .inf α => α

/-- Addition of generalized exponents matching `x^{E₁ + E₂} = x^{E₁} * x^{E₂}`. -/
def ProfiniteExp.add : ProfiniteExp → ProfiniteExp → ProfiniteExp
  | .fin m, .fin n => .fin (m + n)
  | .fin m, .inf α => .inf ((m : ProfiniteInt) + α)
  | .inf α, .fin n => .inf (α + (n : ProfiniteInt))
  | .inf α, .inf β => .inf (α + β)

/-- Extended exponents `ℕ ⊔ {ω}` represented by `WithTop ℕ`, used in Type `(2_ω)` bases. -/
def withTopToProf : WithTop ℕ → ProfiniteExp
  | (m : ℕ) => .fin m
  | ⊤ => .inf 0

/-- Collapse a generalized exponent `E ∈ ℕ ⊔ (ω + ℤ̂)` to `ℕ ⊔ {ω}` by forgetting the `ℤ̂` shift. -/
def ProfiniteExp.toWithTop : ProfiniteExp → WithTop ℕ
  | .fin m => (m : WithTop ℕ)
  | .inf _ => ⊤

/-- Explicit code for a Type `(2_ω)` pseudoidentity `x^{e₀} y^{f₀} ∏_{j=1}^r. -/
structure Type2OmegaCode where
  /-- Initial `x`-exponent `e₀ ∈ ℕ ⊔ {ω}`. -/
  e0 : WithTop ℕ
  /-- Initial `y`-exponent `f₀ ∈ ℕ ⊔ {ω}`. -/
  f0 : WithTop ℕ
  /-- Tail pairs `[(e₁, f₁), ..., (e_r, f_r)]` over `ℕ ⊔ {ω}`. -/
  rest : List (WithTop ℕ × WithTop ℕ)

/-- Evaluate the tail `∏_{j=1}^r (h_j x^{e_j} y^{f_j})` of a Type `(2_ps)` pseudoidentity. -/
noncomputable def evalType2Tail {M : Type*} [Monoid M] [Finite M] (x y : M) : ∀ (rest : List
  (ProfiniteExp × ProfiniteExp)), (Fin rest.length → M) → M
  | [], _ => 1
  | (e, f) :: rs, hs => hs 0 * (e.eval x * (f.eval y * evalType2Tail x y rs (fun j => hs j.succ)))

/-- Semantic satisfaction of a general Type `(2_ps)` pseudoidentity over `ℕ ⊔ (ω + ℤ̂)`. -/
def Type2ProfHolds (e0 f0 : ProfiniteExp) (rest : List (ProfiniteExp × ProfiniteExp)) (M : Type)
  [Monoid M] [Finite M] : Prop := ∀ (x y : M) (hs : Fin rest.length → M), e0.eval x * f0.eval y *
  evalType2Tail x y rest hs = f0.eval y * e0.eval x * evalType2Tail x y rest hs

/-- Reindex variables of an implicit operation along a map `Fin m → Fin n`. -/
def ImplicitOp.reindex {m n : ℕ} (σ : Fin m → Fin n) (u : ImplicitOp m) : ImplicitOp n where
  eval M _ _ a := u.eval M (a ∘ σ)
  map_hom f a := u.map_hom f (a ∘ σ)

/-- Implicit operation evaluating coordinate `i` to a profinite exponent `E`. -/
noncomputable def expToImplicit {n : ℕ} (E : ProfiniteExp) (i : Fin n) : ImplicitOp n :=
  match E with
  | .fin m => ImplicitOp.ofWord (List.replicate m i)
  | .inf α => (omegaAddOp α).compUnary (ImplicitOp.proj i)

/-- Implicit operation representing the tail `h_1 x^{e_1} y^{f_1} ... -/
noncomputable def type2TailOp : ∀ (rest : List (ProfiniteExp × ProfiniteExp)), ImplicitOp
  (rest.length + 2)
  | [] => ImplicitOp.oneOp 2
  | (e, f) :: rs =>
    let xIdx : Fin (rs.length + 1 + 2) := ⟨0, Nat.succ_pos _⟩
    let yIdx : Fin (rs.length + 1 + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    let hIdx : Fin (rs.length + 1 + 2) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩
    let shift : Fin (rs.length + 2) → Fin (rs.length + 1 + 2) := fun i =>
      if i.1 = 0 then xIdx else if i.1 = 1 then yIdx else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (ImplicitOp.proj hIdx).mulOp ((expToImplicit e xIdx).mulOp ((expToImplicit f yIdx).mulOp
      ((type2TailOp rs).reindex shift)))

/-- The concrete `Pseudoidentity` associated to a `Type2OmegaCode` (using only `1`, `*`, `x^ω`). -/
noncomputable def Type2OmegaCode.toPseudoidentity (c : Type2OmegaCode) : Pseudoidentity :=
  let rProf := c.rest.map (fun p => (withTopToProf p.1, withTopToProf p.2))
  let tail := type2TailOp rProf
  let xOp := expToImplicit (withTopToProf c.e0) ⟨0, Nat.succ_pos _⟩
  let yOp := expToImplicit (withTopToProf c.f0) ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  { arity := rProf.length + 2
    lhs := (xOp.mulOp yOp).mulOp tail
    rhs := (yOp.mulOp xOp).mulOp tail }

/-- Total multiplicity `≥ 2` for a list of profinite exponents. -/
def TotalGeTwo (es : List ProfiniteExp) : Prop := (∃ E ∈ es, ∃ α, E = .inf α) ∨
    2 ≤ (es.map (fun E => match E with | .fin m => m | .inf _ => 0)).sum

/-- Validity of a `Type2OmegaCode`: `e₀ ≥ 1`, `f₀ ≥ 1`, total `x ≥ 2`, total `y ≥ 2`. -/
def Type2OmegaCode.IsValid (c : Type2OmegaCode) : Prop := 1 ≤ c.e0 ∧ 1 ≤ c.f0 ∧ TotalGeTwo
  (withTopToProf c.e0 :: c.rest.map (fun p => withTopToProf p.1)) ∧ TotalGeTwo (withTopToProf c.f0
  :: c.rest.map (fun p => withTopToProf p.2))

theorem exists_finite_type2_basis (W : MonoidPseudovariety) : ∃ B₂ : Finset Type2OmegaCode, (∀ c ∈
  B₂, c.IsValid ∧ W.Satisfies c.toPseudoidentity) ∧ ∀ (e0 f0 : ProfiniteExp) (rest : List
  (ProfiniteExp × ProfiniteExp)), e0 ≠ .fin 0 → f0 ≠ .fin 0 → TotalGeTwo (e0 :: rest.map Prod.fst) →
  TotalGeTwo (f0 :: rest.map Prod.snd) → (∀ (N : Type) [Monoid N] [Finite N], W.Mem N →
  Type2ProfHolds e0 f0 rest N) → W.IsSub leePseudovariety → ∀ (M : Type) [Monoid M] [Finite M],
  SatisfiesStar M → (∀ c ∈ B₂, c.toPseudoidentity.Holds M) → Type2ProfHolds e0 f0 rest M := by
  sorry

/-- Countable integral-profinite exponents `ℕ ⊔ (ω + ℤ)` used in Type `(1_{ω+ℤ})` bases. -/
inductive OmegaZExp : Type
  | fin : ℕ → OmegaZExp
  | inf : ℤ → OmegaZExp

/-- Embed `ℕ ⊔ (ω + ℤ)` into `ℕ ⊔ (ω + ℤ̂)`. -/
def OmegaZExp.toProf : OmegaZExp → ProfiniteExp
  | .fin m => .fin m
  | .inf c => .inf (c : ProfiniteInt)

/-- Addition on `ℕ ⊔ (ω + ℤ)` compatible with `toProf`. -/
def OmegaZExp.add : OmegaZExp → OmegaZExp → OmegaZExp
  | .fin m, .fin n => .fin (m + n)
  | .fin m, .inf c => .inf ((m : ℤ) + c)
  | .inf c, .fin n => .inf (c + (n : ℤ))
  | .inf c, .inf d => .inf (c + d)

/-- Evaluate a Type `(1_ps)` word `x^{e_0} h_1 x^{e_1} ... -/
noncomputable def evalType1Word {M : Type*} [Monoid M] [Finite M] (x : M) : ∀ (es : List
  ProfiniteExp), (Fin (es.length - 1) → M) → M
  | [], _ => 1
  | [e], _ => e.eval x
  | e₁ :: e₂ :: es, hs =>
    e₁.eval x * (hs ⟨0, Nat.succ_pos es.length⟩ * evalType1Word x (e₂ :: es) (fun j => hs j.succ))

/-- Semantic satisfaction of a Type `(1_ps)` pseudoidentity `W(e) = W(f)` (same length). -/
def Type1ProfHolds (e f : List ProfiniteExp) (M : Type) [Monoid M] [Finite M] : Prop := ∃ hlen :
  e.length = f.length, ∀ (x : M) (hs : Fin (e.length - 1) → M), evalType1Word x e hs = evalType1Word
  x f (fun j => hs (j.cast (congrArg (· - 1) hlen.symm)))

/-- Implicit operation representing the Type `(1_ps)` word `x^{e_0} h_1 x^{e_1} ... -/
noncomputable def type1WordOp : ∀ (es : List ProfiniteExp), ImplicitOp (es.length - 1 + 1)
  | [] => ImplicitOp.oneOp 1
  | [e] => expToImplicit e ⟨0, Nat.succ_pos 0⟩
  | e₁ :: e₂ :: es =>
    let xIdx : Fin (es.length + 1 + 1) := ⟨0, Nat.succ_pos _⟩
    let hIdx : Fin (es.length + 1 + 1) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    let shift : Fin ((e₂ :: es).length - 1 + 1) → Fin (es.length + 1 + 1) := fun i =>
      if i.1 = 0 then xIdx else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (expToImplicit e₁ xIdx).mulOp ((ImplicitOp.proj hIdx).mulOp ((type1WordOp (e₂ :: es)).reindex
      shift))

/-- Explicit code for a Type `(1_{ω+ℤ})` pseudoidentity `W(e) = W(f)` over `ℕ ⊔ (ω + ℤ)`. -/
structure Type1OmegaZCode where
  /-- Left-hand exponent list `[e_0, ..., e_r]` over `ℕ ⊔ (ω + ℤ)`. -/
  lhs : List OmegaZExp
  /-- Right-hand exponent list `[f_0, ..., f_r]` over `ℕ ⊔ (ω + ℤ)`. -/
  rhs : List OmegaZExp
  /-- Equal block count on both sides. -/
  len_eq : lhs.length = rhs.length
  /-- Nonempty exponent lists (`r + 1 ≥ 1`). -/
  nonempty : lhs ≠ []

/-- Concrete `Pseudoidentity` associated to a `Type1OmegaZCode` (using only `1, *, x^{ω+c}`). -/
noncomputable def Type1OmegaZCode.toPseudoidentity (c : Type1OmegaZCode) : Pseudoidentity :=
  let eP := c.lhs.map OmegaZExp.toProf
  let fP := c.rhs.map OmegaZExp.toProf
  let castIdx : Fin (fP.length - 1 + 1) → Fin (eP.length - 1 + 1) :=
    Fin.cast (congrArg (fun k => k - 1 + 1) ((List.length_map OmegaZExp.toProf).trans
      (c.len_eq.symm.trans (List.length_map OmegaZExp.toProf).symm)))
  { arity := eP.length - 1 + 1
    lhs := type1WordOp eP
    rhs := (type1WordOp fP).reindex castIdx }

/-- A `Type1OmegaZCode` is pure-`ω` if every infinite exponent has integer offset `0` (`x^ω`). -/
def Type1OmegaZCode.IsPureOmega (c : Type1OmegaZCode) : Prop := (∀ u ∈ c.lhs, ∀ d : ℤ, u = .inf d →
  d = 0) ∧ (∀ v ∈ c.rhs, ∀ d : ℤ, v = .inf d → d = 0)

theorem exists_finite_type1_basis (W : MonoidPseudovariety) : ∃ (γ₀ γ₁ : ProfiniteInt) (B₁ : Finset
  Type1OmegaZCode), W.Satisfies (periodPseudoidentity γ₀) ∧ W.Satisfies (centralPseudoidentity γ₁) ∧
  (∀ c ∈ B₁, W.Satisfies c.toPseudoidentity) ∧ ∀ (e f : List ProfiniteExp), e ≠ [] → (∀ (N : Type)
  [Monoid N] [Finite N], W.Mem N → Type1ProfHolds e f N) → ∀ (M : Type) [Monoid M] [Finite M],
  (periodPseudoidentity γ₀).Holds M → (centralPseudoidentity γ₁).Holds M → (∀ c ∈ B₁,
  c.toPseudoidentity.Holds M) →
          Type1ProfHolds e f M := by
  sorry

theorem unary_implicitOp_classification (u : ImplicitOp 1) : ∃! E : ProfiniteExp, ∀ (M : Type)
  [Monoid M] [Finite M] (x : M), u.eval M (fun _ => x) = E.eval x := by
  sorry

/-- The unary index-collapse code `x^m = x^{ω + m}` (`m ∈ ℕ`). -/
def indexCollapseCode (m : ℕ) : Type1OmegaZCode where
  lhs := [.fin m]
  rhs := [.inf (m : ℤ)]
  len_eq := rfl
  nonempty := List.cons_ne_nil _ _

theorem explicit_subpseudovariety_basis (W : MonoidPseudovariety) (hW : W.IsSub leePseudovariety) :
  (∃ (γ₀ : ProfiniteInt) (optM : Option ℕ), W.Satisfies commIdentity.toPseudoidentity ∧ W.Satisfies
  (periodPseudoidentity γ₀) ∧ (∀ m, optM = some m → W.Satisfies (indexCollapseCode
  m).toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  commIdentity.toPseudoidentity.Holds M ∧ (periodPseudoidentity γ₀).Holds M ∧ (∀ m, optM = some m →
  (indexCollapseCode m).toPseudoidentity.Holds M)) ∨ (∃ (γ₀ γ₁ : ProfiniteInt) (B₁ : Finset
  Type1OmegaZCode) (B₂ : Finset Type2OmegaCode), W.Satisfies (periodPseudoidentity γ₀) ∧ W.Satisfies
  (centralPseudoidentity γ₁) ∧ (∀ c ∈ B₁, W.Satisfies c.toPseudoidentity) ∧ (∀ c ∈ B₂, c.IsValid ∧
  W.Satisfies c.toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  starIdentity1.toPseudoidentity.Holds M ∧ starIdentity2.toPseudoidentity.Holds M ∧
  (periodPseudoidentity γ₀).Holds M ∧ (centralPseudoidentity γ₁).Holds M ∧ (∀ c ∈ B₁,
  c.toPseudoidentity.Holds M) ∧ (∀ c ∈ B₂, c.toPseudoidentity.Holds M)) := by
  sorry

theorem every_subpseudovariety_isFinitelyBased (W : MonoidPseudovariety) (hW : W.IsSub
  leePseudovariety) : W.IsFinitelyBased := by
  sorry

/-- Satisfaction of a `Pseudoidentity` on a finite monoid `M : Type u` in any universe `u`. -/
def Pseudoidentity.HoldsUniv.{u} (p : Pseudoidentity) (M : Type u) [Monoid M] [Finite M] : Prop := ∀
  (M₀ : Type) [Monoid M₀] [Finite M₀], (M ≃* M₀) → p.Holds M₀

theorem every_subpseudovariety_isFinitelyBased_univ.{u} (C : ∀ (M : Type u) [Monoid M] [Finite M],
  Prop) (hunit : C PUnit.{u + 1}) (hsub : ∀ {M N : Type u} [Monoid M] [Finite M] [Monoid N] [Finite
  N] (f : M →* N), Function.Injective f → C N → C M) (hquot : ∀ {M N : Type u} [Monoid M] [Finite M]
  [Monoid N] [Finite N] (f : M →* N), Function.Surjective f → C M → C N) (hprod : ∀ {M N : Type u}
  [Monoid M] [Finite M] [Monoid N] [Finite N], C M → C N → C (M × N)) (hstar : ∀ (M : Type u)
  [Monoid M] [Finite M], C M → SatisfiesStar M) : ∃ B : Finset Pseudoidentity, ∀ (M : Type u)
  [Monoid M] [Finite M], C M ↔ ∀ p ∈ B, p.HoldsUniv M := by
  sorry

/-- First-order pure `ω`-terms in `n` variables over the signature `{1, *, (·)^ω}`. -/
inductive PureOmegaTerm (n : ℕ) : Type
  | one : PureOmegaTerm n
  | var : Fin n → PureOmegaTerm n
  | mul : PureOmegaTerm n → PureOmegaTerm n → PureOmegaTerm n
  | omega : PureOmegaTerm n → PureOmegaTerm n

/-- Evaluation of a `PureOmegaTerm` on a finite monoid `M`. -/
noncomputable def PureOmegaTerm.eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) :
  PureOmegaTerm n → M
  | .one => 1
  | .var i => a i
  | .mul s t => s.eval a * t.eval a
  | .omega s => omegaPow 0 (s.eval a)

/-- A pure `ω`-identity `lhs = rhs` in the signature `{1, *, (·)^ω}`. -/
structure PureOmegaIdentity where
  /-- Common arity of both sides. -/
  arity : ℕ
  /-- Left-hand side pure `ω`-term. -/
  lhs : PureOmegaTerm arity
  /-- Right-hand side pure `ω`-term. -/
  rhs : PureOmegaTerm arity

/-- Satisfaction of a `PureOmegaIdentity` on a finite monoid `M`. -/
def PureOmegaIdentity.Holds (p : PureOmegaIdentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a :
  Fin p.arity → M, p.lhs.eval a = p.rhs.eval a

/-- Finite basability by pure `ω`-identities in `{1, *, (·)^ω}`. -/
def MonoidPseudovariety.IsPureOmegaFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B₀ : Finset
  PureOmegaIdentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B₀, p.Holds M

/-- First-order `ω`-terms in `n` variables over the binary `ω`-signature `{1, *, (·)^ω, (·)^{ω -
1}}`. -/
inductive OmegaTerm (n : ℕ) : Type
  | one : OmegaTerm n
  | var : Fin n → OmegaTerm n
  | mul : OmegaTerm n → OmegaTerm n → OmegaTerm n
  | omega : OmegaTerm n → OmegaTerm n
  | omegaInv : OmegaTerm n → OmegaTerm n

/-- Evaluation of an `OmegaTerm` on a finite monoid `M`. -/
noncomputable def OmegaTerm.eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) :
  OmegaTerm n → M
  | .one => 1
  | .var i => a i
  | .mul s t => s.eval a * t.eval a
  | .omega s => omegaPow 0 (s.eval a)
  | .omegaInv s => omegaPow (-1) (s.eval a)

/-- An `ω`-identity `lhs = rhs` in the signature `{1, *, (·)^ω, (·)^{ω - 1}}`. -/
structure OmegaIdentity where
  /-- Common arity of both sides. -/
  arity : ℕ
  /-- Left-hand side `ω`-term. -/
  lhs : OmegaTerm arity
  /-- Right-hand side `ω`-term. -/
  rhs : OmegaTerm arity

/-- Satisfaction of an `OmegaIdentity` on a finite monoid `M`. -/
def OmegaIdentity.Holds (p : OmegaIdentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a : Fin
  p.arity → M, p.lhs.eval a = p.rhs.eval a

/-- Finite basability by `ω`-identities in `{1, *, (·)^ω, (·)^{ω - 1}}`. -/
def MonoidPseudovariety.IsOmegaFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B₀ : Finset
  OmegaIdentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B₀, p.Holds M

/-- The period ideal `J_per(W) ≤ ℤ̂` is topologically generated by an ordinary integer `d ∈ ℕ`. -/
def MonoidPseudovariety.HasIntGeneratedPeriod (W : MonoidPseudovariety) : Prop := ∃ d : ℕ, ∀ γ :
  ProfiniteInt, W.Satisfies (periodPseudoidentity γ) ↔ ∀ m (hm : 0 < m), m ∣ d → γ.res m hm = 0

/-- The central-shift ideal `J_cen(W) ≤ ℤ̂` is topologically generated by an integer `d ∈ ℕ`. -/
def MonoidPseudovariety.HasIntGeneratedCentral (W : MonoidPseudovariety) : Prop := ∃ d : ℕ, ∀ γ :
  ProfiniteInt, W.Satisfies (centralPseudoidentity γ) ↔ ∀ m (hm : 0 < m), m ∣ d → γ.res m hm = 0

theorem aperiodic_subpseudovariety_isPureOmegaFinitelyBased (W : MonoidPseudovariety) (hW : W.IsSub
  leeAperiodicPseudovariety) : W.IsPureOmegaFinitelyBased := by
  sorry

theorem isOmegaFinitelyBased_iff (W : MonoidPseudovariety) (hW : W.IsSub leePseudovariety) :
  W.IsOmegaFinitelyBased ↔ W.HasIntGeneratedPeriod ∧ W.HasIntGeneratedCentral := by
  sorry

/-- The alternating witness word `w_r = [0, 1, 0, 2, ..., 0, r, 0]` on `Fin (r + 1)`. -/
def sigmaRhsWord (r : ℕ) : List (Fin (r + 1)) := 0 :: List.flatMap (fun t : Fin r => [⟨t.1 + 1,
  Nat.succ_lt_succ t.2⟩, 0]) (List.finRange r)

/-- The `(r + 1)`-variable monoid identity `σ_r : x h_1 x ... -/
def sigmaIdentity (r : ℕ) : MonoidIdentity where
  arity := r + 1
  lhs := sigmaRhsWord r
  rhs := 0 :: sigmaRhsWord r

/-- The aperiodic subpseudovariety `U_r = V_fin ∩ Ap ∩ [[σ_r]]` (`r ≥ 1`). -/
def subpseudovarietySigma (r : ℕ) : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M ∧ (sigmaIdentity r).Holds M
  unit_mem := ⟨leePseudovariety.unit_mem, leeAperiodicPseudovariety.unit_mem.2, fun _ => rfl⟩
  submonoid_mem f hf hN :=
    let p := (sigmaIdentity r).toPseudoidentity
    let h0 := leeAperiodicPseudovariety.submonoid_mem f hf ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => hf ((p.lhs.map_hom f a).trans ((hN.2.2 (f ∘ a)).trans (p.rhs.map_hom f
        a).symm))⟩
  quotient_mem f hf hM :=
    let p := (sigmaIdentity r).toPseudoidentity
    let h0 := leeAperiodicPseudovariety.quotient_mem f hf ⟨hM.1, hM.2.1⟩
    ⟨h0.1, h0.2, fun b =>
      let a := fun i => open scoped Classical in Classical.choose (hf (b i))
      let ha : f ∘ a = b := funext fun i => open scoped Classical in Classical.choose_spec (hf (b
          i))
      ha ▸ (p.lhs.map_hom f a).symm.trans ((congrArg f (hM.2.2 a)).trans (p.rhs.map_hom f a))⟩
  prod_mem hM hN :=
    let p := (sigmaIdentity r).toPseudoidentity
    let π₁ : _ →* _ := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
    let π₂ : _ →* _ := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩
    let h0 := leeAperiodicPseudovariety.prod_mem ⟨hM.1, hM.2.1⟩ ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => Prod.ext ((p.lhs.map_hom π₁ a).trans ((hM.2.2 (π₁ ∘ a)).trans
      (p.rhs.map_hom π₁ a).symm)) ((p.lhs.map_hom π₂ a).trans ((hN.2.2 (π₂ ∘ a)).trans
      (p.rhs.map_hom π₂ a).symm))⟩

theorem unbounded_basis_arity (r : ℕ) (hr : 1 ≤ r) : (subpseudovarietySigma r).IsSub
  leeAperiodicPseudovariety ∧ (subpseudovarietySigma r).IsPureOmegaFinitelyBased ∧ ¬ ∃ S : Set
  Pseudoidentity, (∀ p ∈ S, p.arity ≤ r) ∧ ∀ (M : Type) [Monoid M] [Finite M],
  leeAperiodicPseudovariety.Mem M → ((subpseudovarietySigma r).Mem M ↔ ∀ p ∈ S, p.Holds M) := by
  sorry

theorem aperiodic_not_equational_in_lee : leeAperiodicPseudovariety.IsPureOmegaFinitelyBased ∧ ¬ ∃ S
  : Set MonoidIdentity, ∀ (M : Type) [Monoid M] [Finite M], leePseudovariety.Mem M →
  (leeAperiodicPseudovariety.Mem M ↔ ∀ p ∈ S, p.toPseudoidentity.Holds M) := by
  sorry

/-- Code for the Type `(1_ℤ)` pure `ω`-identity `x h x^ω = x^2 h x^ω`. -/
def limitSigmaCode : Type1OmegaZCode where
  lhs := [.fin 1, .inf 0]
  rhs := [.fin 2, .inf 0]
  len_eq := rfl
  nonempty := List.cons_ne_nil _ _

/-- The aperiodic subpseudovariety `U_∞ = V_fin ∩ Ap ∩ [[x h x^ω = x^2 h x^ω]]`. -/
noncomputable def limitSigmaPseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M ∧ limitSigmaCode.toPseudoidentity.Holds M
  unit_mem := ⟨leePseudovariety.unit_mem, leeAperiodicPseudovariety.unit_mem.2, fun _ =>
    Subsingleton.elim _ _⟩
  submonoid_mem f hf hN :=
    let p := limitSigmaCode.toPseudoidentity
    let h0 := leeAperiodicPseudovariety.submonoid_mem f hf ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => hf ((p.lhs.map_hom f a).trans ((hN.2.2 (f ∘ a)).trans (p.rhs.map_hom f
        a).symm))⟩
  quotient_mem f hf hM :=
    let p := limitSigmaCode.toPseudoidentity
    let h0 := leeAperiodicPseudovariety.quotient_mem f hf ⟨hM.1, hM.2.1⟩
    ⟨h0.1, h0.2, fun b =>
      let a := fun i => open scoped Classical in Classical.choose (hf (b i))
      let ha : f ∘ a = b := funext fun i => open scoped Classical in Classical.choose_spec (hf (b
          i))
      ha ▸ (p.lhs.map_hom f a).symm.trans ((congrArg f (hM.2.2 a)).trans (p.rhs.map_hom f a))⟩
  prod_mem hM hN :=
    let p := limitSigmaCode.toPseudoidentity
    let π₁ : _ →* _ := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
    let π₂ : _ →* _ := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩
    let h0 := leeAperiodicPseudovariety.prod_mem ⟨hM.1, hM.2.1⟩ ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => Prod.ext ((p.lhs.map_hom π₁ a).trans ((hM.2.2 (π₁ ∘ a)).trans
      (p.rhs.map_hom π₁ a).symm)) ((p.lhs.map_hom π₂ a).trans ((hN.2.2 (π₂ ∘ a)).trans
      (p.rhs.map_hom π₂ a).symm))⟩

theorem subpseudovariety_not_equational_in_aperiodic : limitSigmaPseudovariety.IsSub
  leeAperiodicPseudovariety ∧ limitSigmaPseudovariety.IsPureOmegaFinitelyBased ∧ ¬ ∃ S : Set
  MonoidIdentity, ∀ (M : Type) [Monoid M] [Finite M], leeAperiodicPseudovariety.Mem M →
  (limitSigmaPseudovariety.Mem M ↔ ∀ p ∈ S, p.toPseudoidentity.Holds M) := by
  sorry

theorem subpseudovariety_lattice_cardinalities : Cardinal.mk (Subpseudovariety leePseudovariety) =
  Cardinal.continuum ∧ Cardinal.mk (Subpseudovariety leeAperiodicPseudovariety) = Cardinal.aleph0 :=
  by sorry

end Mathoverflow183044

end
