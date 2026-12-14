import P.M48721
import P.M35156

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311
open Matrix Complex w581521 w581521.L w175273.S
open w810138 (w613553 w238469 v460876 w040329 v886128)
open w228282 (v602622 w601501 w683382 v453658 w694113 w772616 w599178)
variable {n g r : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r}

def w484432 {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : w295602 n ℚ →ₗ[ℚ] Matrix a b ℚ) : w295602 n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => w246276 R (f (Pi.single i 1))
theorem w229286 {R : Type} [Field R] [CharZero R] {a b : Type} (f : w295602 n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : w295602 n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact w000817 φ _ _
section
variable {R : Type} [Field R] (a : v460876 g R) (v : w772616 g r R) (v' : Matrix (Fin r) (w613553 g) R) (S c d : w599178 r R)
theorem w800414 : (w683382 a v v' S c d).submatrix (w694113 g r ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) = v := by ext; simp [w683382]
theorem w927909 : (w683382 a v v' S c d).submatrix (w694113 g r ∘ .inr ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) = S := by ext; simp [w683382]
theorem w728839 (t : R) (j : Fin r) : v602622 t a v S (w694113 g r (.inr (.inr j))) (w694113 g r (.inr (.inr j))) = t := by simp [v602622, w683382]
theorem w755547 : w601501 0 v = 0 ∧ w601501 v 0 = 0 ∧ w601501 v v = 0 := by simp [w601501]
end
theorem w670045 {q : ℚ} {γ : v460876 g ℚ} {b : w772616 g r ℚ} {c : w599178 r ℚ} (h : w231743 q (γ - 1)) (h' : w231743 q b) (k : w231743 q (bᵀ * J (Fin g) ℚ * γ))
    (k' : w231743 q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : w231743 q (v453658 γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [v453658, w683382, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem w387731 : w231743 1 (J (Fin g) ℚ) := .w683382 w659632 w008213.v480196 w008213 w659632
theorem w935606 {R : Type} [Field R] [CharZero R] : w246276 R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [w246276, J, one_apply, apply_ite]
theorem w923781 {R : Type} [CommRing R] {A : v460876 g R} (h : w238469 A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold w238469 at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : v200799 D μ₀ r B 𝔲)
def v180813 : w295602 n ℚ →ₗ[ℚ] v460876 g ℚ := w484432 (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def w165243 : w295602 n ℚ →ₗ[ℚ] w772616 g r ℚ := w484432 (w694113 g r ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def w603763 : w295602 n ℚ →ₗ[ℚ] w599178 r ℚ := w484432 (w694113 g r ∘ .inr ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def v510590 (j : Fin r) : Matrix (w613553 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ w165243 e)
def w813652 (F : Fin r → Matrix (Fin n) (w613553 g) ℚ) : Prop := ∑ j, v510590 e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * v510590 e j = if i = j then w047994 D ℚ else 0
theorem w233229 (j : Fin r) (x : w295602 n ℚ) : v510590 e j *ᵥ x = fun i => w165243 e x i j := by rw [← toLin'_apply, v510590, toLin'_toMatrix']; rfl
theorem w844588 {A : v460876 g ℚ} {x y : w295602 n ℚ} : A * w165243 e x = w165243 e y ↔ ∀ j, A *ᵥ v510590 e j *ᵥ x = v510590 e j *ᵥ y := by
  simp only [w233229]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : w295602 n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem v762676 : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem w262166 (x y : w295602 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.w059037 x).2.1, mulVec_mulVec]
variable {x y : w295602 n ℚ} {k : ℕ}
theorem w550448 (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := v762676 e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ w825663 B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := w519622 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← w262166, ← w262166, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (w084195 B.D.mem) (funext fun i => ?_)
  have := v989340 (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (v674970 _), z _ _ (v881710 _), z _ _ (w066881 _)]
  simp
theorem w121116 (x : w295602 n ℚ) : e.α *ᵥ v132881 D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← v989340 (D := D) x, mulVec_add, mulVec_add, w550448 e (k := 0) (v881710 x), w550448 e (k := 1) (w066881 x), add_zero, add_zero]
theorem w858388 : e.α *ᵥ x = 0 ↔ v132881 D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := v762676 e
  refine ⟨fun h => w231635 fun v => ?_, fun h => w128633 B.D.mem (w231635 fun v => ?_)⟩
  · rw [w599813, ← mulVec_mulVec, e.inj.2.2.2 _ (v674970 x) ((w121116 e x).trans h) _ (v674970 v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← w262166, ← w121116, mulVec_mulVec _ (v132881 D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem w661122 : e.α *ᵥ D.w = 0 := (w858388 e).2 (w231635 fun v => by
  rw [w599813, ← mulVec_mulVec, show v132881 D ℚ *ᵥ D.w = D.w from (w899749 w579066).1, show ad D.L ℚ D.w *ᵥ _ = _ from v674970 v]; simp)
variable (a : w481439)
include a
theorem v975481 {t A v S} (h : e.ρ x = v602622 t A v S) : v180813 e x = A ∧ w165243 e x = v ∧ w603763 e x = S :=
  ⟨(congrArg w228282.w769232 h).trans ((a.l.w057649 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (w484432 _ _) h).trans (w800414 ..),
    (congrArg (w484432 _ _) h).trans (w927909 ..)⟩
theorem w479829 (x : w295602 n ℚ) : (∃ t, e.ρ x = v602622 t (v180813 e x) (w165243 e x) (w603763 e x)) ∧ w238469 (v180813 e x) ∧ (w603763 e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.w059037 x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.w057649 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := v975481 e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem w658901 (c t : ℚ) (A : v460876 g ℚ) (v : w772616 g r ℚ) (S) : c • v602622 t A v S = v602622 (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.w057649 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem w120991 : e.ρ D.w = v602622 (-1) 0 0 0 := by rw [e.inj.2.2.1, w228282.v599993, ← neg_one_smul ℚ, w658901 a]; simp
theorem w787984 {t t'} (h : e.ρ x = v602622 t (v180813 e x) (w165243 e x) (w603763 e x)) (h' : e.ρ y = v602622 t' (v180813 e y) (w165243 e y) (w603763 e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = v602622 0 (v180813 e x * v180813 e y - v180813 e y * v180813 e x) (v180813 e x * w165243 e y - v180813 e y * w165243 e x + t' • w165243 e x - t • w165243 e y)
      (w601501 (w165243 e x) (w165243 e y) + (2 * t') • w603763 e x - (2 * t) • w603763 e y) := by
  rw [(e.w059037 x).2.2, h, h']
  exact ((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (w479829 e a x).2.1 (w479829 e a y).2.1
theorem v857391 (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = v602622 0 0 (w165243 e x) ((2 : ℚ) • w603763 e x) := by
  obtain ⟨p1, p2, w042049⟩ := v975481 e a (w120991 e a)
  obtain ⟨t, ht⟩ := (w479829 e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, w787984 e a (t := -1) (by rw [p1, p2, w042049, w120991 e a]) ht, p1, p2, w042049]
  simp [w601501]
theorem w586492 (h : x ∈ G D ℚ 0) : w165243 e x = 0 ∧ w603763 e x = 0 := by
  obtain ⟨-, p, q⟩ := v975481 e a (v857391 e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem v321794 (h : x ∈ G D ℚ 1) : e.ρ x = v602622 0 0 (w165243 e x) 0 := by
  have := v857391 e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show w603763 e x = 0 by linear_combination (norm := module) -(v975481 e a this).2.2, smul_zero]
theorem v113116 (h : x ∈ G D ℚ 2) : e.ρ x = v602622 0 0 0 (w603763 e x) := by
  have := v857391 e a h
  have p := (v975481 e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show w165243 e x = 0 by linear_combination (norm := module) p] at this
  simpa [w658901 a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem w462872 (x : w295602 n ℚ) : v180813 e (v132881 D ℚ *ᵥ x) = v180813 e x ∧ w165243 e (w047994 D ℚ *ᵥ x) = w165243 e x ∧ w603763 e (w260135 D ℚ *ᵥ x) = w603763 e x := by
  have h0 := w586492 e a (v674970 x)
  have h1 := v975481 e a (v321794 e a (v881710 x))
  have h2 := v975481 e a (v113116 e a (w066881 x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← v989340 (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem w613636 (j : Fin r) : v510590 e j * w047994 D ℚ = v510590 e j := w231635 fun v => by rw [← mulVec_mulVec, w233229, w233229, (w462872 e a v).2.1]
theorem mk (t : ℚ) (x y z : w295602 n ℚ) : ∃ u, e.ρ u = v602622 t (v180813 e x) (w165243 e y) (w603763 e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (w479829 e a (v132881 D ℚ *ᵥ x)).1
  refine ⟨v132881 D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • w047994 D ℚ *ᵥ y + (1 : ℚ) • w260135 D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, w120991 e a, v321794 e a (v881710 y), v113116 e a (w066881 z), (w586492 e a (v674970 x)).1, (w586492 e a (v674970 x)).2, (w462872 e a x).1, (w462872 e a y).2.1, (w462872 e a z).2.2]
    simp only [((a.l.w057649 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, w121116, w661122, w550448 e (k := 0) (v881710 y), w550448 e (k := 1) (w066881 z), smul_zero, add_zero]
theorem w439204 : ∃ F, w813652 e F := by
  have c : ∀ v : Fin r → w295602 n ℚ, (fun i => ∑ j, e.ρ (v j) (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))) = ∑ j, v510590 e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, w233229]; rfl
  choose v m h using fun k : w613553 g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, v510590 e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => w231635 fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * v510590 e j) *ᵥ x) (x₂ := fun i => (if i = j then w047994 D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [v881710 x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, w613636 e a]
variable (h₀ : μ₀ ∈ w715738 D)
include h₀
omit a in
theorem w137494 : w247045 D := let ⟨_, _, _, p, _⟩ := h₀; w851052 p
theorem v489398 (x : w295602 n ℚ) : e.ρ x = v602622 (-w731930 D ℚ x) (v180813 e x) (w165243 e x) (w603763 e x) := by
  obtain ⟨t, h⟩ := (w479829 e a x).1
  refine h.trans (((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : w260135 D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have w617143 : w047994 D ℚ = 0 := w181408 (R := ℝ) (w250084.trans (w231635 fun v => by
      by_contra c
      have := (p1 _ (v881710 v)).2 (by simpa [w246276] using c)
      rw [← (w730162 (w361513 (v881710 v) (w361513 p.1 (v881710 v)))).2.2, ← w304791, z] at this
      simp [w246276] at this))
    have w : D.w = 0 := (w851052 p).resolve_right (by
      rw [w284523, w891079 D.w, show ad D.L ℚ D.w = 0 from w231635 fun v => by
        have := v674970 (D := D) v
        rw [show v132881 D ℚ *ᵥ v = v by simpa [z, w617143] using v989340 (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := w120991 e a
    rw [w, map_zero, ← zero_smul ℚ (v602622 0 0 0 0), w658901 a] at this
    exact .inl ((((a.l.w057649 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt w231635 z)
    have m := w066881 (D := D) v
    have p := v975481 e a (v113116 e a m)
    have := (v975481 e a (w787984 e a h (t' := 0) (by rw [p.1, p.2.1, v113116 e a m, p.2.2]))).2.2
    rw [w454538 (w137494 h₀) x m, map_smul, p.2.1, (w755547 _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (w550448 e m) ▸ by simp))
    rw [v113116 e a m, s, ← zero_smul ℚ (v602622 0 0 0 0), w658901 a]; simp
theorem w293559 (x y : w295602 n ℚ) : v180813 e (ad D.L ℚ x *ᵥ y) = v180813 e x * v180813 e y - v180813 e y * v180813 e x ∧
    w165243 e (ad D.L ℚ x *ᵥ y) = v180813 e x * w165243 e y - v180813 e y * w165243 e x + -w731930 D ℚ y • w165243 e x - -w731930 D ℚ x • w165243 e y ∧
    w603763 e (ad D.L ℚ x *ᵥ y) = w601501 (w165243 e x) (w165243 e y) + (2 * -w731930 D ℚ y) • w603763 e x - (2 * -w731930 D ℚ x) • w603763 e y :=
  v975481 e a (w787984 e a (v489398 e a h₀ x) (v489398 e a h₀ y))
omit a h₀ in
theorem w172778 (h : v132881 D ℚ *ᵥ y = 0) : w731930 D ℚ y = 0 := by
  rw [← v989340 (D := D) y, h, zero_add, w731930, add_dotProduct, ← w731930, ← w731930, w334558 (k := 0) (v881710 y), w334558 (k := 1) (w066881 y), add_zero]
theorem w691979 (x : w295602 n ℚ) (h : v132881 D ℚ *ᵥ y = 0) : v180813 e x * w165243 e y = w165243 e (ad D.L ℚ x *ᵥ y - w731930 D ℚ x • y) := by
  rw [map_sub, map_smul, (w293559 e a h₀ x y).2.1, w172778 h, ← (w462872 e a y).1, h]; simp
theorem w356495 (h' : v132881 D ℚ *ᵥ x = 0) (h : v132881 D ℚ *ᵥ y = 0) : w601501 (w165243 e x) (w165243 e y) = w603763 e (ad D.L ℚ x *ᵥ y) := by
  rw [(w293559 e a h₀ x y).2.2, w172778 h, w172778 h']; simp
end w175273.w675311
