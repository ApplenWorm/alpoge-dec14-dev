module

public import P.M77340
public import P.M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : w974874 B} {ε γ₀ G : ℝ} {R : Set v297605}

def w536946 (D : w974874 B) (t : D.J → ℝ) : w396639 D → v297605 :=
  Sum.elim (fun a => D.pos a) fun j => D.w578634 j (t j)

theorem w233039 (t : D.J → ℝ) (b : B) : v746049 (w925635 D) (w536946 D t) b = D.w268908 t b := by
  ext x
  simp [v746049, w536946, w925635, w974874.w268908, w974874.w860584, Sum.exists, and_assoc]

theorem w343408 (t : D.J → ℝ) (b : B) :
    w772680 (D.w268908 t b) = Flat.w844658 fun h : {h // w925635 D h = b} => w536946 D t h := by
  rw [w661398, ← w233039, v746049, Set.image_eq_range]
  rfl

theorem w330758 (hD : D.w767388 ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (w925635 D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.w069986 b
  cases h : D.w263723 a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.w160781 i)).ne'
    exact ⟨.inr j, (hD.w066481 _ _ (hD.w434994 j)).trans (by
      rw [hD.w066481 _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

include hR in
theorem w492940 (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem w839152 (j : D.J) : D.w555256 j ∈ R :=
  convexHull_min (hR _) hc (hD.w839152 j)

include hD hc hR in
theorem w372827 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, w536946 D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact w492940 hR a
  · exact hc.lineMap_mem (w492940 hR _) (w839152 hD hc hR j) (t j).2

def w053222 (t : D.J → Set.Icc (0 : ℝ) 1) (h : w396639 D) : R :=
  ⟨w536946 D (fun j => t j) h, w372827 hD hc hR t h⟩

def w481695 (ψ : w838692 R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) - w772680 (D.w268908 (fun j => t j) b)

end mem

def w602506 (D : w974874 B) (t : D.J → ℝ) : ℝ := ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b))

def shift (D : w974874 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (w536946 D t h) (w536946 D t' h)

theorem w789650 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem w511071 (t t' : D.J → ℝ) (b : B) :
    |w772680 (D.w268908 t b) - w772680 (D.w268908 t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (w536946 D t h) (w536946 D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [w343408, w343408, abs_sub_le_iff]
  constructor
  · linarith [w013001 _ _ h0 fun h : {h // w925635 D h = b} => hle h.1]
  · linarith [w013001 _ _ h0 fun h : {h // w925635 D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem w583826 (b : B) : Continuous fun t : D.J → ℝ => w772680 (D.w268908 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => w511071 t t' b) ?_
  simpa [shift] using ((w789650 (D := D) t').tendsto t').const_mul Real.pi

theorem w339189 : Continuous (w602506 D) := by
  unfold w602506
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (w583826 b)

theorem w365631 (t : D.J → ℝ) : w602506 D t ≤ ∑ b, w772680 (D.v048733 b) := by
  unfold w602506
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [w343408]; exact w680041 _)

variable (F : Flat) (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

theorem w627281 (hγ : 0 < γ₀) {ψ : w838692 R B G} (hψ : ψ.w024565 F.tov412880 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ w481695 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := w330758 hD hγ b
  have : Nonempty {h // w925635 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.w563412 (F := F.tov412880.v663963 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // w925635 D h = b} => w053222 hD hc hR t h)
  rw [v412880.w155191, Flat.w385255] at h1
  rw [w481695, w343408]
  exact sub_nonneg.2 h1

theorem w645079 (hG : 0 < G) {ψ : w838692 R B G} (hψ : ψ.w024565 F.tov412880 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.w573331 hG (F := F.tov412880.v663963 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) (fun h => w053222 hD hc hR t' h)
  simp only [v412880.w153851, F.w749239] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => w925635 D h = b)
    (by simp) fun h => dist (w536946 D (fun j => t j) h) (w536946 D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem w053686 (hγ : 0 < γ₀) (hG : 0 < G) (T : w889322 B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 R B G),
      w668408 F (fun b => convexHull ℝ (D.w268908 (fun j => t j) b)) ψ →
        e₀ + κ * w602506 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 R B G),
      ψ.w024565 F.tov412880 Subtype.val id →
        e₀ - η + κ * w602506 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, w481695 hD hc hR ψ t b := by
  by_contra w713276
  push_neg at w713276
  choose w684822 w799676 hψs hlt using w713276
  set C := e₀ + κ * ∑ b, w772680 (D.v048733 b) with w517777
  have w647923 n : 0 ≤ ∑ b, w481695 hD hc hR (w799676 n) (w684822 n) b :=
    sum_nonneg fun b _ => w627281 F hD hc hR hγ (hψs n) (w684822 n) b
  have w700477 (n : ℕ) : (n : ℝ) * ∑ b, w481695 hD hc hR (w799676 n) (w684822 n) b < C := by
    linarith [hlt n, (w799676 n).v479103 T y, w517777,
      mul_le_mul_of_nonneg_left (w365631 (D := D) fun j => (w684822 n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := w838692.w645728 hG 𝒰 w799676
  obtain ⟨t', -, w082701⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map w684822 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (w684822 n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp w082701
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have w779527 b : v746049 (w925635 D) (Subtype.val ∘ w053222 hD hc hR t') b = D.w268908 (fun j => t' j) b :=
    w233039 _ b
  have hadm := w712962 F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (w330758 hD hγ)
    (w053222 hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (w799676 n).I b fun a : {a // w925635 D a = b} => w053222 hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // w925635 D a = b} => w053222 hD hc hR t' a)) :=
      (hlim (w889322.w975943 b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((w583826 b).tendsto _).comp hts')).add
      (((w789650 (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← w779527] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => w627281 F hD hc hR hγ (hψs n) (w684822 n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (w700477 n).le)
    rw [w481695] at h2
    dsimp only [Function.comp_apply]
    linarith [w645079 F hD hc hR hG (hψs n) (w684822 n) t' b]
  simp only [w779527] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((w339189.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (w647923 n)]
  linarith [h t' ψ' hadm]

end w357961.v174784.w283413
