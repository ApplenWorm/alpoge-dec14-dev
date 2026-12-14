import P.M06813
import P.M96474
import P.M35830

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w415103
open Matrix

theorem w221963 (ad : w608183.w078328) : w444742 := fun D _ β m ω c =>
  ((w608183.w421579.w306240.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : w926680.w975152) (cn : w964983.w731612) (w537118 : w964983.w388141) (lv : F.w249175) : w355254 := by
  intro D y₁ m
  have e := w434278 D y₁ m
  obtain ⟨-, -, -, h, j, -, w630743, w367541, w030712⟩ := tr (w671426 D y₁ m) D (1 : w427199 D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : w295602 D.n ℝ => show (1 : w427199 D.n ℝ) * w581521.ad D.L ℝ x = w581521.ad D.L ℝ ((1 : w427199 D.n ℝ) *ᵥ x) * (1 : w427199 D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (w537118 (w671426 D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (w671426 D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (w367541 y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 w630743) k) ((M f).2
    ⟨(show (fun x => f ((1 : w427199 D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : w473129 D.n) g (y : w295602 D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have w437510 (h : w427199 D.n ℝ) (r : w964983.w379299 D h) (G : w427199 D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.w825404 G y * j y = j (h *ᵥ y) * (w671426 D y₁ m).w825404 G y := by
    subst s
    exact (congrArg (fun x => w926680.w917840 D h x * j y) (one_mulVec y)).symm.trans
      ((w030712 h h (show h * (1 : w427199 D.n ℝ) = (1 : w427199 D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (w437510 _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (v089970 γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem w620971 (hc : Lie.w725101) (co : Lie.w264051) (ad : w608183.w078328) (tr : w926680.w975152) (cn : w964983.w731612) (w537118 : w964983.w388141) (lv : F.w249175) : w321748 :=
  w951852 hc co (move tr cn w537118 lv) (w819114 hc co (w221963 ad))
end w581521.w209888.w415103
