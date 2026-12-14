import P.M74162
import P.M15538

set_option autoImplicit false
noncomputable section
namespace w872523.P.w819151
open w630365 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open w595962 (w683817 v589840 w633309)

section
variable {α β κ : Type}

theorem w305434 [Fintype β] (n : ℕ+) (x : Matrix α β w603599) (y : Matrix β κ w603599) : w293067 n (x * y) = w293067 n x * w293067 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype)

theorem w393610 (n : ℕ+) (a : Matrix α β ℤ) : w293067 n (v930430 w603599 a) = v930430 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype) _

theorem w915738 [Fintype β] [DecidableEq β] {x y : Matrix α β w603599} (h : ∀ n p, w293067 n x *ᵥ p = w293067 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem w565318 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (v930430 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem v042732 [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : v930430 ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : v930430 ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← w565318, ← k, mulVec_mulVec, ← w099627, h, o, smul_mulVec, one_mulVec]

theorem v750444 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((v930430 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : w186652} {A B : w864268 K} {g g' : ℕ} {e : v864631 →+* ℂ}

def ad (P : w207321 A) : w807688.w207321 (w691979 A) := Additive.ofMul P

def w098554 (f : A.toGrp ⟶ B.toGrp) : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => v490268 f P.hom Q.hom

theorem w240363 (f : A.toGrp ⟶ B.toGrp) : w633309 (w098554 f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem w987996 (f : A.toGrp ⟶ B.toGrp) (s : w807688.v419327 K) (P : w807688.w207321 (w691979 A)) :
    w098554 f (s • P) = s • w098554 f P :=
  Category.assoc (w807688.w985940 _ (w807688.w815726 s)) P.hom f.hom.hom

theorem inj : Function.Injective (w807688.w300491.map (w691979 A) e rfl : w807688.w207321 (w691979 A) →+ _) :=
  v790910.w350878 (w357067.w664428.w321856 (w691979 A)) e rfl

variable {Φ : w196953 A g} {Φ' : w196953 B g'} {F : w683817 (w691979 A) e g} {F' : w683817 (w691979 B) e g'}
  {φ ψ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B)} {a : Matrix (v589840 g') (v589840 g) ℤ}

variable (Φ Φ' φ a) in
def v193248 : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (v930430 (ZMod n) a *ᵥ p)))

theorem w691357 (h : w178482 F F' φ a)
    (t : ∀ (n : ℕ+) (m : v589840 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : v589840 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    v193248 Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, v750444])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (w565318 (ZMod n) a m)).trans (t' n _))).symm)

theorem v008408 (Φ : w196953 A g) (s : v419327 K) (n : ℕ+) (p) :
    w670872 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (w293067 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem v816448 (h : v193248 Φ Φ' φ a) (s : v419327 K) (k : ∀ P, φ (w670872 s • P) = w670872 s • φ P) :
    v930430 w603599 a * Φ.L.ρ s = Φ'.L.ρ s * v930430 w603599 a := w915738 fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [v008408, h, h, v008408] at this
  have : v930430 (ZMod n) a *ᵥ w293067 n (Φ.L.ρ s) *ᵥ p = w293067 n (Φ'.L.ρ s) *ᵥ v930430 (ZMod n) a *ᵥ p := (Φ'.w560527 n).1 this
  rw [w305434, w305434, w393610, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem w974209 (Φ : w196953 A g) (h : w633309 φ) (k : w633309 ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  w595962.w136485 h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.w560527 ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem v106221 (p : w633309 φ) (h : v193248 Φ Φ' φ a) (c : ∀ s, v930430 w603599 a * Φ.L.ρ s = Φ'.L.ρ s * v930430 w603599 a)
    (s : w807688.v419327 K) (P : w807688.w207321 (w691979 A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', w670872 s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := w974209 Φ (v790910.w561542.w985654 p (w670872 s)⁻¹) p fun n q => by
    change (w670872 s)⁻¹ • φ ((w670872 s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, v008408, h, h, v008408, mulVec_mulVec, mulVec_mulVec, ← w393610, ← w305434, ← w305434, c]
  have : (w670872 s)⁻¹ • φ ((w670872 s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem w786194 (h : w178482 F F' φ a) {δ : ℕ} (i : w310676 a δ) {P : w807688.w207321 (w691979 A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.w930496.surj (w807688.w300491.map (w691979 A) e rfl P)
  obtain ⟨x, rfl⟩ := F.w154870.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : v930430 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.w154870.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (v042732 ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end w872523.P.w819151

open w872523.P.w819151 CategoryTheory in
theorem w872523.P.w380683 (_ : w872523.w023956) (lin : w872523.w013658) : w872523.w674062 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, w749974 w630365.v864631⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (w240363 f)
    have m := w691357 r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => v816448 m s (w987996 f _)⟩, m, fun δ i P hP => ?_⟩
    exact w786194 r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := w691357 r t t'
    obtain ⟨f, hf⟩ := v790910.w671985.w362751 (A := w357067.w664428.w321856 (w691979 A)) (B := w357067.w664428.w321856 (w691979 B)) (φ := φ)
      ⟨p, v106221 p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := v134199 w630365.v864631 (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : w807688.w207321 (w691979 A))).symm.trans ((congrArg w807688.w300491.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : w807688.w207321 (w691979 B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := w974209 Φ (w240363 f) (w240363 f') fun n q => (h n q).trans (h' n q).symm
    exact w013012 (v790910.w671985.v849161 (A := w357067.w664428.w321856 (w691979 A)) (B := w357067.w664428.w321856 (w691979 B)) fun P => DFunLike.congr_fun this P)
