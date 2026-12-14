module

public import P.M77340
public import P.M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : w974874 B} {ε γ₀ G : ℝ} {R : Set v297605}

def w536946 (D : w974874 B) (t : D.J → ℝ) : w396639 D → v297605 := Sum.elim (fun a => D.pos a) fun j => D.w578634 j (t j)

theorem w233039 (t : D.J → ℝ) (b : B) : v746049 (w925635 D) (w536946 D t) b = D.w268908 t b := by
  ext p
  simp [v746049, w974874.w268908, w925635, w536946, and_assoc]

theorem w343408 (t : D.J → ℝ) (b : B) : w772680 (D.w268908 t b) = Flat.w844658 fun h : {h // w925635 D h = b} => w536946 D t h := by
  rw [w661398, ← w233039, v746049, Set.image_eq_range]
  rfl

theorem w330758 (hD : D.w767388 ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (w925635 D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.w069986 b
  rcases hc : D.w263723 a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.w160781 i)).ne'
    refine ⟨.inr j, (hD.w066481 _ _ (hD.w434994 j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.w066481 a i hc]

section mem
variable (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

include hR in
theorem w492940 (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem w839152 (j : D.J) : D.w555256 j ∈ R := convexHull_min (hR _) hc (hD.w839152 j)

include hD hc hR in
theorem w372827 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, w536946 D (fun j => t j) h ∈ R
  | .inl a => w492940 hR a
  | .inr j => hc.lineMap_mem (w492940 hR _) (w839152 hD hc hR j) (t j).2

def w053222 (t : D.J → Set.Icc (0 : ℝ) 1) (h : w396639 D) : R := ⟨w536946 D (fun j => t j) h, w372827 hD hc hR t h⟩

def w481695 (ψ : w838692 R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) - w772680 (D.w268908 (fun j => t j) b)

end mem

def w602506 (D : w974874 B) (t : D.J → ℝ) : ℝ := ∑ b, (w772680 (D.v048733 b) - w772680 (D.w268908 t b))

def shift (D : w974874 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (w536946 D t h) (w536946 D t' h)

theorem w270497 (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem w789650 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem w372669 (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem w511071 (t t' : D.J → ℝ) (b : B) :
    |w772680 (D.w268908 t b) - w772680 (D.w268908 t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (w536946 D t h) (w536946 D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (w536946 D t h) (w536946 D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [w343408, w343408, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨w013001 _ _ (w270497 t t') fun v => h v,
    w013001 _ _ (w270497 t t') fun v => dist_comm (w536946 D t v) _ ▸ h v⟩

theorem w583826 (b : B) : Continuous fun t : D.J → ℝ => w772680 (D.w268908 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => w511071 t t' b) ?_
  simpa [w372669] using ((w789650 t').tendsto t').const_mul Real.pi

theorem w339189 : Continuous (w602506 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (w583826 b)

theorem w365631 (t : D.J → ℝ) : w602506 D t ≤ ∑ b, w772680 (D.v048733 b) :=
  sum_le_sum fun b _ => sub_le_self _ (w343408 t b ▸ w680041 _)

variable (F : Flat) (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

theorem w363144 {ψ : w838692 R B G} (hψ : ψ.w024565 F.tov412880 Subtype.val id) :
    ψ.w024565 (F.tov412880.v663963 Subtype.val) id id := fun T y => hψ T y

theorem w627281 (hγ : 0 < γ₀) {ψ : w838692 R B G} (hψ : ψ.w024565 F.tov412880 Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ w481695 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := w330758 hD hγ b
  have : Nonempty {h // w925635 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.w563412 (w363144 F hψ) b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h
  rw [v412880.w155191, F.w385255] at h1
  rw [w481695, w343408, sub_nonneg]
  exact h1

theorem w645079 (hG : 0 < G) {ψ : w838692 R B G} (hψ : ψ.w024565 F.tov412880 Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.w573331 hG (w363144 F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [v412880.w153851, F.w749239]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (w925635 D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (w536946 D (fun j => t j) h) (w536946 D (fun j => t' j) h)).symm

theorem w053686 (hγ : 0 < γ₀) (hG : 0 < G) (T : w889322 B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 R B G),
      w668408 F (fun b => convexHull ℝ (D.w268908 (fun j => t j) b)) ψ → e₀ + κ * w602506 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 R B G), ψ.w024565 F.tov412880 Subtype.val id →
      e₀ - η + κ * w602506 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, w481695 hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := w838692.w645728 hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have w855606 : ψ'.w024565 F.tov412880 Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => w627281 F hD hc hR hγ (hψ n) (t n)
  have w740289 : ∀ b, Tendsto (fun n => w481695 hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, w772680 (D.v048733 b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (w365631 (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).v479103 T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t' h) ≤
      w772680 (D.w268908 (fun j => t' j) b) := fun b => by
    have h1 := ((w740289 b).add (((w583826 b).tendsto _).comp ht)).add
      (((w789650 fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [w372669, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := w645079 F hD hc hR hG (hψ n) (t n) t' b
    simp only [w481695, Function.comp, sub_add_cancel]
    exact h2
  have hadm := w712962 F hG w855606 (w330758 hD hγ) (w053222 hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg w772680 (w233039 _ b).symm)
  have w817660 : ∀ b, v746049 (w925635 D) (Subtype.val ∘ w053222 hD hc hR t') b = D.w268908 (fun j => t' j) b :=
    w233039 _
  simp only [w817660] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * w602506 D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((w339189.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end w357961.v174784.w283413
