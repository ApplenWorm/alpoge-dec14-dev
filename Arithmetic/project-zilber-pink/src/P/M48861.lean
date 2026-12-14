module

public import P.M23301
public import P.M96213
public import P.M15707
public import P.M17583
public import P.M01722
public import P.M79006
public import P.M50030
public import P.M44202
public import P.M03106
public import P.M30268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

variable (w : w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem w188270 {A : v746865} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w377017 {A : v746865} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w188270 _ _ _

private theorem w663543 {A : v746865} {ι : Type} (l : List ι) (z : A.M.F) (u : ι → A.M.F) :
    (l.map fun i => w530770 z (u i)).sum ≤ w530770 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (w828581 _ _ _)

private theorem w391302 {A : v746865} {ι : Type} (s : Finset ι) (u : ι → A.M.F) (z : A.M.F) :
    ∑ i ∈ s, w530770 (u i) z ≤ w530770 (w381257 s u) z := by
  rw [w044525]
  simp_rw [w044525 (u _) z]
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w663543 _ _ _

private theorem w973023 {m : ℕ} (X X' : w131897 → ZMod m) :
    v780494 (fun ω => w136914 X ω ≠ w136914 X' ω) ≤ v780494 (fun ω => X ω ≠ X' ω) :=
  w357961.w080701.v724198.w344807 fun ω h heq => h (by unfold w136914; rw [heq])

private theorem w360199 {A : v746865} {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : A.M.F) := fun g _ => w834850 g

theorem w178017.w847589 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) (X X' : ∀ α, w131897 → ZMod (q α))
    {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, w131897 → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : w369767 fun ω α => (X α ω, W α ω))
    (hX' : ∀ α, w369767 (X' α)) (κ : ∀ α, Δ α → ℤ) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, |(κ α d : ℝ)| ≤ τ₀ * q α)
    (hpr : ∀ α, v780494 (fun ω => X' α ω ≠ v156606 (X α) (fun ω => κ α (W α ω)) ω) ≤ τ₀) :
    dist (w.v377735 J X' ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω))
        (w.v377735 J X ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω)) ≤
      Fintype.card σ * (70 * sc.e + 40 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, w922893⟩ := w834876.1 hU
  have w815779 : ∀ α, w369767 (X α) := fun α => (w250976.1 (hV1 α)).1
  have w527015 : ∀ α, w369767 (W α) := fun α => (w250976.1 (hV1 α)).2.1
  have w300802 : ∀ α, Indep (X α) (W α) := fun α => (w250976.1 (hV1 α)).2.2
  have w514117 : ∀ α, w369767 (v156606 (X α) (fun ω => κ α (W α ω))) := fun α =>
    (Indep.w381272 (w815779 α) (w300802 α) fun d => Equiv.addRight ((κ α d : ℤ) : ZMod (q α))).1
  have hΦ : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by unfold w176568; positivity
  have w694585 : w380137 W := w908958 w922893 fun α => Prod.snd
  have w102697 : w851296 w.A.tow058570 (fun ω α => W α ω) = w381257 Finset.univ fun α => w851296 w.A.tow058570 (W α) := by
    have h := w582714 w.A.tow058570 ⟨(2 : ℚ), by norm_num, by norm_num⟩ w694585 (fun α => (w527015 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold w392675
    refine w660159 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (w851296 w.A.tow058570 (W α)).v463997 = 0 ∧
      v050344 (fun ω => (X α ω, W α ω)) (w851296 w.A.tow058570 (W α)) := fun α =>
    ⟨w538099 _ (w527015 α).1, (w866599 (w527015 α).1).mono fun ω ω' h => congrArg Prod.snd h⟩
  have w513829 : ∀ α, ((J α).Y (X α)).v463997 = 0 ∧ v050344 (fun ω => (X α ω, W α ω)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).tow223076.mean _ (w815779 α), ((J α).tow223076.fix _ (w815779 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have w639965 : ∀ α, ((J α).Y (v156606 (X α) (fun ω => κ α (W α ω)))).v463997 = 0 ∧
      v050344 (fun ω => (X α ω, W α ω)) ((J α).Y (v156606 (X α) (fun ω => κ α (W α ω)))) := fun α =>
    ⟨(J α).tow223076.mean _ (w514117 α), ((J α).tow223076.fix _ (w514117 α)).mono fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [v156606, h1, h2]⟩
  have w575353 := w154686 w922893 w513829 hF
  have r1 := w154686 w922893 w639965 hF
  calc dist (w.v377735 J X' ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω))
        (w.v377735 J X ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω))
      ≤ dist (w.v377735 J X' ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω))
          (w.v377735 J (fun α => v156606 (X α) (fun ω => κ α (W α ω))) ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω)) +
        dist (w.v377735 J (fun α => v156606 (X α) (fun ω => κ α (W α ω))) ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω))
          (w.v377735 J X ⊞₂ w851296 w.A.tow058570 (fun ω α => W α ω)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold w178017.v377735
        refine (w377017 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact w178017.w514595.w979577 w (J α) (J α) (hX' α) (w514117 α) w242663
          ((w973023 _ _).trans (hpr α))
      · rw [w102697]
        unfold w178017.v377735
        rw [w575353.1, r1.1]
        refine (w377017 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((w340130 (w527015 α).1).trans (hΔ α)).trans sc.w935568
        exact w178017.w514595.w703757 w (J α) (w815779 α) (w527015 α).1 (w300802 α) hH (κ α) w242663 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem w178017.w296375 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, w131897 → ZMod (q α)) (hX : ∀ α, w369767 (X α)) (hX' : ∀ α, w369767 (X' α))
    {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (hpr : ∀ α, v780494 (fun ω => X α ω ≠ X' α ω) ≤ τ₀) :
    dist (w.w664843 J s X) (w.w664843 J s X') ≤ Fintype.card σ * s₀ * (20 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold w178017.w664843
  refine (w377017 _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.w126749
    unfold w176568
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [w903466.v039638]
        have h1 := w178017.w514595.w979577 w (J α) (J α) (hX α) (hX' α) w242663
          ((w973023 _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem w178017.w425618 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X : ∀ α, w131897 → ZMod (q α)) (hX : ∀ α, w369767 (X α)) (B : w036615)
    (hB : w225675 (B.top w.A.tow058570) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * w604244 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      w530770 (w.w664843 J s X) (B.v480196 w.A.tow058570) := by
  unfold w178017.w664843
  refine le_trans ?_ (w391302 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.w126749
    positivity
  calc -(∑ α, (s α : ℝ) * w604244 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-w604244 sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, w530770 (s α • (J α).Y (X α)) (B.v480196 w.A.tow058570) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [w126598]
        have h1 := w178017.w514595.w390090 w (J α) (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem w178017.w230320 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) (X : ∀ α, w131897 → ZMod (q α))
    (hX : ∀ α, w369767 (X α)) {Δ : Type} (Z : w131897 → Δ) (w512847 : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ w530770 (w.v377735 J X) (w851296 w.A.tow058570 Z) := by
  unfold w178017.v377735
  refine le_trans ?_ (w391302 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => w178017.w514595.w817524 w (J α) (hX α) w512847 hH

theorem w178017.w244874 {b a c : σ → ℕ → ℝ → ℝ≥0} {w166199 w073512 : σ → ℕ} [∀ α, NeZero (w166199 α)] [∀ α, NeZero (w073512 α)]
    (J : ∀ α, w.w514595 sc (q α) (b α)) (w173335 : ∀ α, w.w514595 sc (w166199 α) (a α)) (w121925 : ∀ α, w.w514595 sc (w073512 α) (c α))
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X Z : ∀ α, w131897 → ZMod (q α))
    (U₀ : ∀ α, w131897 → ZMod (w166199 α)) (w249891 : ∀ α, w131897 → ZMod (w073512 α))
    (hU : w369767 fun ω α => (Z α ω, U₀ α ω, w249891 α ω))
    (w636690 : ∀ α, w704569 (X α) (fun ω => (Z α ω, U₀ α ω, w249891 α ω))) (hXY : ∀ α, w369767 (v908891 (X α) (w249891 α)))
    {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (hpr : ∀ α, v780494 (fun ω => w136914 (X α) ω ≠ w136914 (Z α) ω + w136914 (U₀ α) ω) ≤ τ₀) :
    ∑ α, (s α : ℝ) * w081091 sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      w530770 (w.v377735 J X) ((w.w664843 w173335 s U₀ ⊞₂ w.w664843 w121925 s w249891) ⊞₂ w392675 w.A.tow058570 Z s) := by
  obtain ⟨w857782, w806241⟩ := w834876.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.w126749
    unfold w176568
    positivity
  have w815779 : ∀ α, w369767 (X α) := fun α => (w250976.1 (hXY α)).1
  have w336062 : ∀ α, w369767 (Z α) := fun α => (w250976.1 (w857782 α)).1
  have w718065 : ∀ α, w369767 (U₀ α) := fun α => (w250976.1 (w250976.1 (w857782 α)).2.1).1
  have w687803 : ∀ α, w369767 (w249891 α) := fun α => (w250976.1 (w250976.1 (w857782 α)).2.1).2.1
  have hA : ∀ α, (s α • (w173335 α).Y (U₀ α)).v463997 = 0 ∧
      v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω)) (s α • (w173335 α).Y (U₀ α)) := fun α =>
    ⟨by rw [w560912.w064075, (w173335 α).tow223076.mean _ (w718065 α), mul_zero],
      (w181844.w979112 ((w173335 α).tow223076.fix _ (w718065 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, (s α • (w121925 α).Y (w249891 α)).v463997 = 0 ∧
      v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω)) (s α • (w121925 α).Y (w249891 α)) := fun α =>
    ⟨by rw [w560912.w064075, (w121925 α).tow223076.mean _ (w687803 α), mul_zero],
      (w181844.w979112 ((w121925 α).tow223076.fix _ (w687803 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, (s α • w851296 w.A.tow058570 (Z α)).v463997 = 0 ∧
      v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω)) (s α • w851296 w.A.tow058570 (Z α)) := fun α =>
    ⟨by rw [w560912.w064075, w538099 _ (w336062 α).1, mul_zero],
      (w181844.w979112 (w866599 (w336062 α).1) _).mono fun ω ω' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, (s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)).v463997 = 0 ∧
      v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω)) (s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)) := fun α =>
    ⟨by rw [w560912.w115079, (hA α).1, (hC α).1, add_zero], w181844.w005887 (hA α).2 (hC α).2⟩
  have w014238 : ∀ α, ((s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)) ⊞₂ s α • w851296 w.A.tow058570 (Z α)).v463997 = 0 ∧
      v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω))
        ((s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)) ⊞₂ s α • w851296 w.A.tow058570 (Z α)) := fun α =>
    ⟨by rw [w560912.w115079, (hAC α).1, (hF α).1, add_zero], w181844.w005887 (hAC α).2 (hF α).2⟩
  have w513829 : ∀ α, ((J α).Y (X α)).v463997 = 0 ∧ v050344 (fun ω => (Z α ω, U₀ α ω, w249891 α ω)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).tow223076.mean _ (w815779 α), ((J α).tow223076.fix _ (w815779 α)).mono (w636690 α)⟩
  have r1 := w154686 w806241 hA hC
  have r2 := w154686 w806241 hAC hF
  have w080042 := w154686 w806241 w513829 w014238
  have key : ∀ α, (s α : ℝ) * w081091 sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      w530770 ((J α).Y (X α)) ((s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)) ⊞₂ s α • w851296 w.A.tow058570 (Z α)) := by
    intro α
    obtain ⟨w081952, hUY, w750698⟩ := w250976.1 (w857782 α)
    have w419952 : w369767 (v908891 (Z α) (U₀ α)) :=
      w250976.2 ⟨w081952, w718065 α, w750698.mono (fun _ _ h => h) fun ω ω' h => congrArg Prod.fst h⟩
    have hg := w818887 w (J α) (w173335 α) (s α) w419952 (w815779 α) w242663 (hpr α)
    have w804405 : w521195 (s α • w851296 w.A.tow058570 (Z α)) := (w386961 (w336062 α).1).smul _
    have w004698 : v050344 (v908891 (U₀ α) (w249891 α)) (s α • (w173335 α).Y (U₀ α)) :=
      (w181844.w979112 ((w173335 α).tow223076.fix _ (w718065 α)) _).mono fun ω ω' h => congrArg Prod.fst h
    have hCf : v050344 (v908891 (U₀ α) (w249891 α)) (s α • (w121925 α).Y (w249891 α)) :=
      (w181844.w979112 ((w121925 α).tow223076.fix _ (w687803 α)) _).mono fun ω ω' h => congrArg Prod.snd h
    have w795422 : (s α • (w173335 α).Y (U₀ α) ⊞₂ s α • (w121925 α).Y (w249891 α)) ⊞₂ s α • w851296 w.A.tow058570 (Z α) =
        s α • (w121925 α).Y (w249891 α) ⊞₂ (s α • (w173335 α).Y (U₀ α) ⊞₂ s α • w851296 w.A.tow058570 (Z α)) := by
      rw [w661912 _ (s α • w851296 w.A.tow058570 (Z α)), w661912 (s α • (w173335 α).Y (U₀ α)),
        w181844.w867783 w750698 w804405 (w181844.w979112 (w866599 (w336062 α).1) _) hCf w004698,
        w661912 (s α • w851296 w.A.tow058570 (Z α))]
    have w226095 : w521195 (s α • (w121925 α).Y (w249891 α)) := (w518011 ((w121925 α).tow223076.mean _ (w687803 α))).smul _
    have w819175 : w530770 (s α • (w121925 α).Y (w249891 α)) ((J α).Y (X α)) = 0 := by
      have hi := w352282.w437832 (W := w.A.tow058570) (w250976.1 (hXY α)).2.2.symm (y := 0) w226095
        (w181844.w979112 ((w121925 α).tow223076.fix _ (w687803 α)) _) (w360199 _) ((J α).tow223076.fix _ (w815779 α))
      rwa [w360789, w468558] at hi
    rw [w795422]
    have h1 := w828581 ((J α).Y (X α)) (s α • (w121925 α).Y (w249891 α))
      (s α • (w173335 α).Y (U₀ α) ⊞₂ s α • w851296 w.A.tow058570 (Z α))
    rw [w044525 _ (s α • (w121925 α).Y (w249891 α)), w819175, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * w081091 sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * w081091 sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold w178017.v377735 w178017.w664843 w392675
  rw [r1.1, r2.1, w080042.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end w883580
