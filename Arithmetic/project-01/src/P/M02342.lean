import P.M74162

set_option autoImplicit false
noncomputable section
namespace w872523.P.w496948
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

theorem v750444 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((v930430 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : w186652} {A B : w864268 K} {g g' : ℕ} {e : v864631 →+* ℂ}

def ad (P : w207321 A) : w807688.w207321 (w691979 A) := Additive.ofMul P

theorem inj : Function.Injective (w807688.w300491.map (w691979 A) e rfl : w807688.w207321 (w691979 A) →+ _) :=
  v790910.w350878 (w357067.w664428.w321856 (w691979 A)) e rfl

variable {Φ : w196953 A g} {Φ' : w196953 B g'} {F : w683817 (w691979 A) e g} {F' : w683817 (w691979 B) e g'}
  {φ : w807688.w207321 (w691979 A) →+ w807688.w207321 (w691979 B)} {a : Matrix (v589840 g') (v589840 g) ℤ}

theorem w691357 (h : w178482 F F' φ a)
    (t : ∀ (n : ℕ+) (m : v589840 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : v589840 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : v589840 g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (v930430 (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, v750444])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (w565318 (ZMod n) a m)).trans (t' n _))).symm)

theorem v008408 (Φ : w196953 A g) (s : v419327 K) (n : ℕ+) (p) :
    w670872 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (w293067 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end w872523.P.w496948

open w872523.P.w496948 Matrix Multiplicative in
theorem w872523.P.w831843 (_ : w872523.w023956) (lin : w872523.w013658) : w872523.w905015 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (v790910.w561542.w985654 p (w670872 s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, w915738 fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := w691357 r' t t' n (w293067 n (Φ.L.ρ s) *ᵥ q)
    rw [← v008408 Φ s n q] at h1
    change w670872 s • φ ((w670872 s)⁻¹ • w670872 s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, w691357 r t t', v008408] at h1
    have k := (Φ'.w560527 n).1 h1
    rw [w305434, w305434, w393610, w393610, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
