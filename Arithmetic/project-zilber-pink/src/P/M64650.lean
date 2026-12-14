import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M14486
import P.M50828
import P.M34245
import P.M11101
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma w271727 {𝔩 : Lie g} {A : v460876 g ℚ} (hA : A ∈ 𝔩) : toR A ∈ w398963 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma w187522 {𝔩 w431854 : Lie g} (h : 𝔩 ≤ w431854) : w398963 𝔩 ≤ w398963 w431854 :=
  Submodule.span_mono (Set.image_mono h)

private lemma w478025 (𝔞 𝔟 : Lie g) : w398963 (𝔞 ⊓ 𝔟) = w398963 𝔞 ⊓ w398963 𝔟 := by
  have h := (w890549 g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma w582682 : w398963 (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma w779672 {𝔞 𝔟 : Lie g} (h : w398963 𝔞 ≤ w398963 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((w495906 g).2.2 𝔟).2.1 A).1 (h (w271727 hA))

private lemma w976864 {𝔩 : Lie g} (h : w522554 𝔩) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) :
    w238469 Y := by
  obtain ⟨𝔰, w796640, w252542⟩ := (w890549 g).2.1
  exact (w252542 Y).1 (w187522 (fun A hA => (w796640 A).2 (h A hA)) hY)

private lemma w090641 {𝔩 : Lie g} (h : ∀ Y ∈ w398963 𝔩, w238469 Y) : w522554 𝔩 := by
  obtain ⟨𝔰, w796640, w252542⟩ := (w890549 g).2.1
  intro A hA
  exact (w796640 A).1 ((((w495906 g).2.2 𝔰).2.1 A).1 ((w252542 _).2 (h _ (w271727 hA))))

private lemma w428315 {τ : w300491 g} {Y : v460876 g ℝ} : Y ∈ v034485 τ ↔ w040329 τ * Y + Y * w040329 τ = 0 := by
  simp [v034485, LinearMap.mem_ker]

private lemma w790352 {𝔥 : Lie g} {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    τ ∈ v232593 𝔥 ↔ w040329 τ ∈ w398963 𝔥 := by
  have h := ((w550940 g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, w513829, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, w040329 τ, hc, (h _).2 rfl⟩

private lemma w306047 {𝔥 : Lie g} {τ : w300491 g} (h : w668408 𝔥 τ) : w496948 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((w495906 g).2.2 𝔥).2.2.1 _ h.2.2 _ (w271727 hA)⟩

private lemma w709058 {𝔥 : Lie g} {J Y : v460876 g ℝ} (w513829 : J ∈ w398963 𝔥) (w303204 : J * J = -1)
    (hY : Y ∈ w398963 𝔥.normalizer) (w033702 : J * Y + Y * J = 0) : Y ∈ w398963 𝔥 := by
  have hb : ∀ Z ∈ w398963 𝔥, Y * Z - Z * Y ∈ w398963 𝔥 := by
    intro Z w512847
    induction w512847 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((w890549 g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left w033702
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, w303204]
    simp
  have hm := ((w495906 g).2.2 𝔥).2.2.1 J w513829 _ (hb J w513829)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, w303204]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma w670227 {𝔥 : Lie g} {τ τ' : w300491 g} (h : w668408 𝔥 τ) (h' : w496948 𝔥 τ') :
    τ' ∈ v232593 𝔥 := by
  obtain ⟨𝔰, w796640, w252542⟩ := (w890549 g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (w796640 A).2 (h.2.1 A hA)⟩
  have hrs := w478025 𝔥.normalizer 𝔰
  have hadm : w668408 (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (w796640 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, w187522 hle h.2.2⟩
  have hcx : w040329 τ' ∈ w398963 (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((w890549 g).2.2.1 𝔥 _).2 h'.2.2, (w252542 _).2 ((w550940 g).1 τ' hτ').2.1⟩
  have hsub : v460018 (𝔥.normalizer ⊓ 𝔰) τ ⊆ v460018 𝔥 τ := by
    refine (((w504161 g _ τ (w306047 hadm)).2.2.2.1 𝔥 (w306047 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact w709058 h.2.2 ((w550940 g).1 τ hτ).1 hY.1.1 (w428315.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (w790352 hτ').2 (by simpa using add_mem hd h.2.2)

private lemma w177861 {𝔩 w431854 : Lie g} (τ : w300491 g) (h : 𝔩 ≤ w431854) : w457948 𝔩 τ ≤ w457948 w431854 τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (w187522 h)))

private lemma w744954 {𝔩 w431854 : Lie g} {τ : w300491 g} (hl : w496948 𝔩 τ) (hl' : w496948 w431854 τ)
    (hle : 𝔩 ≤ w431854) (w424745 : w457948 w431854 τ ≤ w457948 𝔩 τ) : slice w431854 τ = slice 𝔩 τ := by
  have h7 := w070936 g τ hl.1
  have hsub : w398963 𝔩 ⊓ v034485 τ ≤ w398963 w431854 ⊓ v034485 τ := inf_le_inf_right _ (w187522 hle)
  have heq : w398963 𝔩 ⊓ v034485 τ = w398963 w431854 ⊓ v034485 τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 w431854 hl').2.2.2]
    have := w177861 τ hle
    omega
  ext s
  rw [(h7.2.2.2 w431854 hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : w237774 τ s ∈ w398963 𝔩 ⊓ v034485 τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def w235861 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma w821526 {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : v460876 g ℚ} :
    x ∈ w235861 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma w996102 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    w398963 (w235861 𝔞 𝔩 h) = w398963 𝔞 ⊔ w398963 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (w821526.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (w271727 ha))
      (Submodule.mem_sup_right (w271727 hl))
  · exact sup_le (w187522 fun x hx => w821526.2 (Submodule.mem_sup_left hx))
      (w187522 fun x hx => w821526.2 (Submodule.mem_sup_right hx))

private lemma w949500 (τ₀ s t : w300491 g) : w237774 τ₀ (s - t) = w237774 τ₀ s - w237774 τ₀ t := by
  ext i j
  simp [w237774, w596062, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma w634270 {J : v460876 g ℝ} (w303204 : J * J = -1) (X : v460876 g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, w303204]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, w303204]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma w481304 {𝔞 𝔩 𝔥 : Lie g} {τ : w300491 g} (ha : w496948 𝔞 τ) (hl : w496948 𝔩 τ) (hh : w496948 𝔥 τ)
    (hs : w398963 𝔥 = w398963 𝔞 ⊔ w398963 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := w070936 g τ hτ
  have w303204 := ((w550940 g).1 τ hτ).1
  apply le_antisymm
  · intro s w721173
    rw [(h7.2.2.2 𝔥 hh).1] at w721173
    obtain ⟨hsym, hY⟩ := w721173
    have w817816 := w428315.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, w824370, b, w917417, hab⟩ := Submodule.mem_sup.1 hY
    set P : v460876 g ℝ → v460876 g ℝ := fun X => (1 / 2 : ℝ) • (X + w040329 τ * X * w040329 τ) with hP
    have hPa : P a ∈ w398963 𝔞 := Submodule.smul_mem _ _ (add_mem w824370 ((w085930 g 𝔞 τ ha).1 a w824370))
    have hPb : P b ∈ w398963 𝔩 := Submodule.smul_mem _ _ (add_mem w917417 ((w085930 g 𝔩 τ hl).1 b w917417))
    have hsum : P a + P b = w237774 τ s := by
      rw [← (w634270 w303204 (w237774 τ s)).2 w817816, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (w428315.2 (w634270 w303204 a).1)
      (w976864 ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [w949500, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s w721173
      rw [(h7.2.2.2 𝔞 ha).1] at w721173
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨w721173.1, Submodule.mem_sup_left w721173.2⟩
    · intro s w721173
      rw [(h7.2.2.2 𝔩 hl).1] at w721173
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨w721173.1, Submodule.mem_sup_right w721173.2⟩

private lemma w971858 (S : Submodule ℂ (w300491 g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] w300491 g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem w764068 : w753698 := by
  intro g τ
  obtain ⟨𝔰, w796640, w252542⟩ := (w890549 g).2.1
  have w454536 : ∀ τ' ∈ w499241 g, w040329 τ' ∈ w398963 𝔰 := fun τ' hτ' =>
    (w252542 _).2 ((w550940 g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : w300491 g}, w668408 𝔥 τ → τ' ∈ v232593 𝔥 → w668408 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (w790352 h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 w707706
    have hτ : τ ∈ w499241 g := w707706.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (w796640 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [w478025]
      exact ⟨(w790352 hτ).1 w707706, w454536 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [w790352 hτ', w478025] at h
        exact (w790352 hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [w790352 hτ'] at h ⊢
        rw [w478025]
        exact ⟨h, w454536 τ' hτ'⟩
  · intro 𝔥 h
    have hN := w306047 h
    have hτ := h.1
    have hmt := (w890549 g).2.2.2.2 τ hτ
    have hle : v804134 τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => w306047 (hadm h h'), w670227 h⟩,
      fun τ' => ⟨hadm h, fun h' => (w790352 h'.1).2 h'.2.2⟩, w177861 τ hle,
      fun w424745 => w744954 (w306047 hmt.1) hN hle w424745⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((w790352 h'.1).1 h') h.2.2⟩
    · intro h'
      exact (w790352 h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨w347955, w424706⟩ := (w890549 g).2.2.2.2 τ hτ
    have hnorm : v804134 τ ≤ 𝔩.normalizer := w424706 _ (((w890549 g).2.2.1 𝔩 (w040329 τ)).2 hl.2.2)
    have hrs := w996102 (v804134 τ) 𝔩 hnorm
    have w223311 : w668408 (w235861 (v804134 τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, w090641 fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := w976864 w347955.2.1 ha
        have h2 := w976864 hl.2.1 hb
        unfold w238469 at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left w347955.2.2
    have hN := w306047 w223311
    have h7 := w070936 g τ hτ
    refine ⟨_, w223311, fun τ' h' => ?_, w779672 (hrs ▸ le_sup_left), ?_⟩
    · refine (w790352 h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        w040329 τ' - w040329 τ ∈ w398963 (w235861 (v804134 τ) 𝔩 hnorm)) w223311.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (v804134 τ) τ) (slice 𝔩 τ)
      rw [← w481304 (w306047 w347955) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (w306047 w347955)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have w122652 : w496948 ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [w238469]
      · simp [toR]
    have w368745 : w668408 𝔰 τ := ⟨hτ, fun A hA => (w796640 A).1 hA, w454536 τ hτ⟩
    refine ⟨w122652, ?_, 𝔰, w368745, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [w582682, Submodule.mem_bot, sub_eq_zero] at hd
        exact (w550940 g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (w790352 h).2 (w454536 τ' h)⟩
    · have h7 := w070936 g τ hτ
      rw [← (h7.2.2.2 𝔰 (w306047 w368745)).2.2.1]
      refine w971858 _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (w306047 w368745)).1]
      exact ⟨And.left, fun hs => ⟨hs, (w252542 _).2 (h7.1 s hs).1⟩⟩

end w810138
