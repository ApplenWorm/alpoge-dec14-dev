import P.M87685
import P.M44305
import P.M18682

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w205455 w175273.w892357 MvPolynomial
open w228282 (co w833695 w247873)
open w299695 (E Le w524132 v791119 w718892)
open w399838.B (w276613)
open w581521.w964983 (v376252 v930430)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem w376627.mono {g r M a : ℕ} (h : w376627 g r M a b) : w376627 g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.w609506 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.w013419 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem w380327.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : w380327 D t Λ a j b 𝒥) : w380327 D t Λ a j b' 𝒥 :=
  ⟨h.w499379, h.law, h.low, fun y m => (h.w013419 y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem w413510.mono {e : v200799 D μ₀ r B 𝔲} (h : w413510 e b) : w413510 e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => w399838.B.w942054 (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem w864498 {Γ} : w281062 D μ₀ Γ b ⊆ w281062 D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => w399838.B.w942054 ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem w419881 {F k R} (g : w399838.w265480 F) (b : w524132 R) (l : k ≤ 999) : E k R ≤ F R := w029068 (m := 0) g b le_rfl l
theorem w931238 (w747348 : w228282.w971503) (w222759 : w228282.w363719) : w178906 := by
  rintro fs sc sr up F w983202 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal w234606 Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have w595790 : w524132 (R + M) := w234606.w744622.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (w234606.mono le_rfl le_self_add) ⟨w299695.w689939 95 le_add_self, w718892 95 (w302158.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w735801 bal w234606
  rw [w299695.w579519] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (w595790.E _) p (w299695.up p') (w299695.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R w302158).mono (w299695.up (w299695.w689939 3 le_self_add))) fs (sc.mono (w299695.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (w747348 g' 0).2 g r M
  have w382937 : ∀ μ ∈ v202846 D μ₀, (show w810138.w300491 (g' + 0) from τ (e.σ μ).2) ∈ w228282.w982834 g' 0 := fun μ m =>
    ⟨(ms _ (v749107 e m).2.1).1, ms _ (v749107 e m).2.1⟩
  have ev : ∀ μ ∈ v202846 D μ₀, ∀ P, eval (w228768 (co M) (fun y => w810138.w814753 M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (v458770 e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : w247873 g' 0 M, co M (show w810138.w300491 (g' + 0) from τ (e.σ μ).2) k = w810138.w814753 M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((w747348 g' 0).1 _ (w382937 μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (v749107 e m).1 _ (w382937 μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have w236842 := w595790.mono (show _ ≤ δ + R + M by omega)
    exact (w299695.w689939 2 (v791119 (k := 1 + 95) w236842 (.add (.v570375 (w718892 _ (by omega))) (.v570375 (w299695.w689939 _ (by omega)))))).trans
      ((w299695.w579519 _ _ _).trans_le (w419881 w983202 w236842 (by norm_num)))
  refine w425964 (D := D.v906890) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (v458770 e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((w222759 g r g' 0).1 _ _).1.2 ⟨(v749107 e m).1, w382937 μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, w864498 le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end w837530.v821721
