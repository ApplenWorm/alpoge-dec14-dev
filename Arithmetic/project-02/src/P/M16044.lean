import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w660530)
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w964861 (hR : w749415) (hF : w695697) {a : v235887 K dep τ} (hK : K.w306008)
    (V : a.w516549) {g : w354531} {z : ι → K.C → ℤ} {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) K.π) :
    K.w765278 a.F (w346892 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.w485201 52)
      90 1 := by
  obtain ⟨h₀, -, -, w275348, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at w275348
  have w325487 : w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.w581994 (w536022 dep))).carry a.F (w093002 K dep z) (w346892 K dep z) g
    (G.wt dep s t) (V.x s t) (K.w485201 60) 99 1 1 a.w024166.1 w325487 w275348 (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (w346892 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.w841343 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem w572142 (hS : w973191) {a : v235887 K dep τ} (hK : K.w306008)
    (w965514 : v088177 K dep τ) (V : a.w516549) {g : w354531} {z : ι → K.C → ℤ} {s t : w036615 dep → ℝ≥0} (l : ℤ)
    (hw : w660530 s t)
    (h : K.w765278 a.F (w346892 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.w485201 52) 90 1) :
    a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK w965514 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem w614420 : w780080 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK w965514 V
  have w043798 : ∀ (g : w354531) z s t (l : ℤ), w660530 s t →
      w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) K.π →
      a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := w964861 hR hF hK V hw.1 hoff
    refine ⟨w572142 hS hK w965514 V l hw hrp, fun hle => w572142 hS hK w965514 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.v364617 x → w878527 K a.q a.w892880 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨w043798, fun x hx => ⟨(w043798 (a.mv x.y) x.y x.s x.t _ hx.2 (a.w616100 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := w964861 hR hF hK V hx.2.1 (a.w616100 x.y (hadm x hx))
  have w054873 := V.w247121 x.s x.t x.β
  have hb : |((V.w499190 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.w485201 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [w054873.1, w054873.2]
  have h₁ := hS a hK w965514 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.w485201 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [v479324.w306008.w759747]
    field_simp [hK.w885716.ne', (hK.w654653 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.w654653 4) (hK.v321964 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.w485201 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK w965514 _ (V.val x) _ (V.w253013 x) _ _ _ _ h₁).1 hle le_rfl

end w439130.w906888.w682013.v992012
