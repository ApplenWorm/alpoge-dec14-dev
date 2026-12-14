import P.M68763

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open MvPolynomial hiding funext
open Matrix Complex w581521.Z.v080436 w581521.w240050.K
open w581521.w234091 (w912113 w303234 w014140)
open w581521.w964983 (w731612)
open w581521.w964983.P (w963817 v834731)
open w581521.v783488 (w122178)
open w581521.w240050 (v276258)
open w581521.W (v200799)
open w581521.H (v481252)
open w810138.F (w357546)
variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {M N w r Δ s : ℕ} {x y : w295602 D.n ℝ} {U : w508236 D.n} {z : w295602 D.n ℝ → Fin r → ℂ}

theorem w914503 : D.w457948 U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem w592189 (dg : w969794) (ind : w226838) (w924829 : F.w311857) (E : v200799 D 3 w z Δ) (L : w816164 D Γ M) (h : D.w496948 U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, v594145 (v208596 D Γ k) (D.v460018 U x) (δ₀ * (k + C₀) ^ D.w457948 U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ w407988 D Γ U x δ ∧
    (∀ k, w112245 (v208596 D Γ (w * (k + C))) (D.v460018 U x) (δ * (k + D.w457948 U x).choose (D.w457948 U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.w457948 U x + 1) → w295602 D.n ℝ → ℂ), ∀ h ∈ v208596 D Γ j, (∃ y ∈ D.v460018 U x, h y ≠ 0) →
      (∀ i, g i ∈ v208596 D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.v460018 U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.v460018 U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (v208596 D Γ) _ z w _ δ₀ C₀ (w779923 D Γ) (w753831 (w924829 D U x h).2.2.2.2.2.2.2.1 ⟨x, w250030 h.1⟩) w579066
    (fun i => w618240 L.2.2.2 (E.w357546 i)) (fun k f a => (E.int M k f L.1 (w618240 L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.w457948 U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) w914503)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (w914503.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem w448990 (ub : w944365) (dg : w969794) (ind : w226838) (w925231 : w006228) (al : w655437) (w924829 : F.w311857) (w590779 : F.w078834) : w782148 := by
  intro D w r z Δ Γ M U x d s E L h dl w511153
  classical
  obtain ⟨y₀, -, w253539, gen⟩ := w590779 D U x _ h isOpen_univ ⟨x, trivial, w250030 h.1⟩
  obtain ⟨M0, w654583, l1, w079641⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := w517735 M0 le_rfl (le_refl (D.w499190 3))
  obtain ⟨P, hP⟩ : ∃ P : w473129 D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, v089970 (g * γ) '' D.v460018 U x = D.v460018 U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : Set (w295602 D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.w499190 3, ¬ P γ ∧ y ∈ v089970 γ '' D.v460018 U x :=
    ⟨{y | ∃ γ ∈ D.w499190 3, ¬ P γ ∧ y ∈ v089970 γ '' D.v460018 U x}, fun _ => Iff.rfl⟩
  have w617143 : ∀ g ∈ Γ, ∀ y ∈ Z, v089970 g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (w512847 _).1 m
    exact (w512847 _).2 ⟨g * γ, mul_mem (w079641 a) b, mt (p1 g a γ) n, y', m', w963817 _ _ _⟩
  have w020316 : ∀ Λ ≤ Γ, w059429 Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact w617143 g (l a) y m)
    fun _ => w884074
  have w209388 : ∀ a ∈ D.w499190 3, P a → v089970 a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (w512847 _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, w581521.L.w963817 (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [w963817, ← e, w303234])]
  obtain ⟨C, hC⟩ := ub D Γ (D.w499190 3) M _ Z y₀ (s.filter fun a => a ∈ D.w499190 3 ∧ P a) L ⟨M0, w654583, l1.trans w079641, le_rfl⟩ w079641
    (fun _ a => a.1) (w753831 (w924829 D U x h).2.2.2.2.2.2.2.1 ⟨_, w253539⟩) w253539 ⟨w278335.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (w512847 _).1 m
      exact w308752 b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := v207764 (w779923 D (D.w499190 M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        w059429 (D.w499190 M) (v089970 (ρ q) '' D.v460018 U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := w731930 (r1 q) h
          beta_reduce
          rw [b]
          refine w959885 w925231 al M0 w654583 a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (w617143 g (l1 u) y' ((w512847 _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (w512847 _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← w963817, inv_mul_cancel_right]⟩⟩, w020316 _ l1⟩ (w020316 _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, w209388 a u v⟩)
    (fun m => w209388 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, w581521.L.v834731]⟩) (by rwa [v834731]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (w512847 _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := w511153 _ (mul_mem (w079641 a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (w079641 a) u)).1 (w079641 t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := w592189 dg ind w924829 E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => w322209 (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => w322209 (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem w361913 (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : w810138.F.v827334 X θ 𝒯)
    (s : w810138.F.w989219 X (w357546 θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, w810138.F.v556251 X (w357546 θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((w303567 A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (w278335.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → w427199 D.n ℚ}
theorem w308428 {v : w295602 D.n ℚ} : v ∈ w647417 δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [w647417, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem w415315 : y ∈ w398963 (w647417 δ) ↔ ∀ j, v481252 D (δ j) y = y :=
  ⟨fun h j => (L.w934931 (W := LinearMap.eqLocus (w343542 (δ j)).mulVecLin .id)).2 (fun v a => (L.w506176 _ v).trans
    (congrArg w729349 (w308428.1 a j))) h, fun h => L.w990276.2 fun φ => w308428.2 fun j =>
      (L.w717446 φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem w500940 (i : ∀ j, D.v463352 D (δ j)) (m : x ∈ D.X) (h : ∀ j, v481252 D (δ j) x = x) : D.w668408 (w647417 δ) x :=
  ⟨m, fun v a v' a' => w308428.2 fun j => (L.w954675.w059037 (i j).2.2.1 v v').trans (by rw [w308428.1 a j, w308428.1 a' j]), w415315.2 h⟩
theorem w654492 (h : ∀ j, v481252 D (δ j) x = x) : y ∈ D.v460018 (w647417 δ) x ↔ y ∈ D.X ∧ ∀ j, v481252 D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (w415315.2 h)).trans w415315
def w381933 (δ : Fin s → w427199 D.n ℚ) : Set (w295602 D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.w499190 3, v481252 D (δ j) y = v089970 γ y}
theorem w300765 (h : ∀ j, ∃ β ∈ D.w499190 3, δ' j = w430843 β * δ j) : w381933 δ ⊆ w381933 δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, w873907, e', w442933, w963817]⟩⟩
variable (i : ∀ j, D.v463352 D (δ j)) (l : ∀ j, ∀ γ ∈ D.w499190 M, ∃ β ∈ D.w499190 3, δ j * w430843 γ = w430843 β * δ j)
include i l
theorem w848087 (cn : w731612) (c : w122178 D) (E : v200799 D 3 w z Δ) (w654583 : 3 ∣ M) : ∃ T ⊆ v208596 D (D.w499190 M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = w381933 δ := by
  have f := fun j a b => mul (w779923 D (D.w499190 M)) (w618240 (w912113 w654583) (E.w357546 a)) (w359074 cn c (i j) (l j) (E.w357546 b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.w030417 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * v276258 D (w343542 (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * v276258 D (w343542 (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (v121055 (w779923 D (D.w499190 M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, v276258, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (w692588 cn (w011259 (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (w430380 (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (v481252 D (δ j) y) a ≠ 0 := fun e => n _ (w430380 (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact w416847 a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show w343542 (δ j) *ᵥ y = _ from e, show z (v089970 γ y) a = _ from (E.w357546 a).2 γ g y m,
      show z (v089970 γ y) b = _ from (E.w357546 b).2 γ g y m]
    ring
theorem w565700 (al : w655437) (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) (M0 : 0 < M) (w654583 : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, v481252 D (δ j) x = x) :
    Maximal (fun W => w810138.F.w989219 D.X (w357546 θ) W ∧ W ⊆ w381933 δ) (w059429 (D.w499190 M) (D.v460018 (w647417 δ) x)) := by
  have A := al D M _ θ 𝒯 M0 w654583 b
  have w456755 : ∀ j β γ y, δ j * w430843 β = w430843 γ * δ j → v481252 D (δ j) (v089970 β y) = v089970 γ (v481252 D (δ j) y) := fun j β γ y e => by
    rw [← w442933, ← w442933, ← w873907, e, w873907]
  refine ⟨⟨(A _ _ (L.w115923 (w500940 i m h))).1, ?_⟩, fun W ⟨w785121, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨w308752 u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (w912113 w654583 u)), by rw [w456755 j β γ y e, ((w654492 h).1 n).2, w963817, w303234]⟩
  haveI : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (w473129 D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := w361913 w303567 p2 b.model w785121 ((Set.to_countable {γ : Fin s → w473129 D.n | (∀ j, γ j ∈ D.w499190 3) ∧
      ∃ y ∈ D.X, ∀ j, v481252 D (w430843 (γ j) * δ j) y = y}).image fun γ => w059429 (D.w499190 M) {y ∈ D.X | ∀ j, v481252 D (w430843 (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.v460018 (w647417 fun j => w430843 (γ j) * δ j) y = _ from Set.ext fun _ => w654492 e]
    exact (A _ _ (L.w115923 (w500940 (fun j => w846888 (w287438 (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, v481252 D (w430843 (γ j)⁻¹ * δ j) y = y := fun j => by rw [w873907, e, w442933, w303234]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, w884074 ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (w884074 (w250030 m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (w654492 h).2 ⟨w308752 u n'.1, fun j => ?_⟩, by rw [w963817, w303234]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, v481252 D (w430843 (γ j) * δ j) y = y → v089970 (β * γ j) (v481252 D (δ j) y) = v089970 β y := fun y a => by
    rw [w963817, ← w442933 (γ j), ← w873907, a]
  rw [w456755 j β ε y e, w403989 v (mul_mem (w912113 w654583 u) (g j)) (w430380 (i j) n.1)
    ((w456755 j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem v453658 (ad : w760297) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : w512839 X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, w810138.F.w989219 X (w357546 θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, w112245 (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : v593690 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, w456038, w475049⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := w450358 (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((w475049 _ (Subtype.mem _)).trans (by omega))] at this)
    (w322209 (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := w475049 i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem w916966 (cn : w731612) (ch : v783488.w832119) (w007793 : w584708) (ad : w760297) (dg : w969794) (ind : w226838) (w925231 : w006228) (al : w655437) (w924829 : F.w311857)
    (w303567 : w810138.F.w513889) (p2 : w810138.F.w260135) : w711653 := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 w269440 h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have w654583 := (dvd_mul_right 3 _).trans w269440
  obtain ⟨-, -, -, w579066, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := w925231 D M M0 w654583
  obtain ⟨K, G⟩ := w161120 b
  have I := fun i j => w971319 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, w622489 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ w935529 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.w499190 M, ∃ β ∈ D.w499190 3, δ i j * w430843 γ = w430843 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := w358394 (I i j) ⟨_, a1 i j⟩ (a2 i j) w269440 (w751940 g)
    obtain ⟨β, w747348, w583709⟩ := w728312 (w846888 (w846888 (I i j) (w287438 g)) (w886663 (I i j))) s1 s2
    exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I i j))]⟩
  have am := fun i => w500940 (I i) (h i).1 fun j => ((h i).2 j).2.2
  have w382937 := fun i => w565700 (I i) (l i) al w303567 p2 M0 w654583 b (h i).1 fun j => ((h i).2 j).2.2
  have w293545 := fun i => (al D M _ θ 𝒯 M0 w654583 b _ _ (L.w115923 (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 w654583 b ⊤ D.y₀ ⟨w964983.P.w350410, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩
  rw [show w059429 (D.w499190 M) (D.v460018 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact w308752 g n.1)
    fun y n => w884074 ⟨n, L.w889875⟩] at t1 t2
  have de : D.w457948 ⊤ D.y₀ = W.v426578 D := by rw [w063846.w457948, inf_eq_right.2 fun _ _ => L.w889875]; rfl
  have w388209 : ∀ i e, v593690 (v208596 D (D.w499190 M)) (⋃₀ {W | w810138.F.dim D.X (w357546 θ) W = e ∧ Maximal (fun W => w810138.F.w989219 D.X (w357546 θ) W ∧ W ⊆ w381933 (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.w457948 ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := w848087 (I i) (l i) cn c E w654583
    rw [← v, ← t2]
    refine w007793 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) w579066 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.w030417 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, w618240 (w912113 w654583) (E.w357546 a), a0⟩
  choose d C _ d1 d2 _ using fun i => w592189 dg ind w924829 E ⟨M0, w654583, le_rfl, w912113 w654583⟩ (L.w115923 (am i)) fun k =>
    w322209 (w388209 i _ k) subset_rfl (fun y n => ⟨_, ⟨w293545 i, w382937 i⟩, w884074 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have w042049 : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.w457948 (w647417 (δ i)) (x i),
    Nat.lt_succ_of_le (w914503.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (w042049 _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have w954871 : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → w381933 (δ i') ⊆ w381933 (δ i) :=
    fun i i' e => w300765 fun j => by
      obtain ⟨S, s1, s2⟩ := w670186.1 (w234091.w825642 w269440 (w014140.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := w772506 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, w747348, w583709⟩ := w728312 (M := 3) (w846888 (I i j) (w886663 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (w823828 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, w747348, by rw [w583709, nonsing_inv_mul_cancel_right _ _ (w823828 (I i' j))]⟩
  have k : ∀ i, _ → D.w457948 (w647417 (δ i)) (x i) = D.w457948 (w647417 (δ i₀)) (x i₀) ∧ w381933 (δ i) = w381933 (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (w954871 _ _ u.1.symm).antisymm (w954871 _ _ u.1)⟩
  refine (v453658 (w := w) (C := C) ad G _ (fun i u => ?_) (w388209 i₀ (D.w457948 (w647417 (δ i₀)) (x i₀)))
    (W := fun i => w059429 (D.w499190 M) (D.v460018 (w647417 (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(w382937 i).1.1, Set.subset_sUnion_of_mem ⟨(w293545 i).trans e1, e2 ▸ w382937 i⟩, fun j v le => inj (le.antisymm ((w382937 i).2
      ⟨(w382937 j).1.1, (w382937 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (w884074 n)⟩
  · have w448475 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left w448475 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (w914503.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (w914503.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (w042049 _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (w914503.trans nn) 2)))

end w581521.w209888.w771673
