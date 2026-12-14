import P.M96978
import P.M33608
import P.M21942
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w194719 (F : w196953) : w641763.w583561 := fun _ _ _ h =>
  have u : w886607 (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.w532563 h u, F.w816948 h u, fun _ => F.w831031 h u, fun _ => F.w980762 h⟩
theorem w643279 : w886607 (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem w163321 (𝔩 : Lie (g + r)) : v482476 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem w283938 {G : ℕ} {α β : w467740 G} {a b c : Lie G} (h : w810138.w773707 (v886128 α.1) b c) (k : w810138.w773707 (v886128 β.1) a b) :
    w810138.w773707 (v886128 (α * β).1) a c := w237743 fun A => by rw [w238173, w998303 k, w998303 h]
theorem w261230 {G : ℕ} {α : w467740 G} {a b : Lie G} (h : w810138.w773707 (v886128 α.1) a b) : w810138.w773707 (v886128 (α⁻¹).1) b a :=
  w237743 fun A => by rw [w998303 h, w571660]
theorem w419772 {R : Type} [CommRing R] (A B : Bool → v460876 (g + r) R) : v388347 A * v388347 B = v388347 fun j => A j * B j :=
  w585479 fun s t => by rw [w796968, w071019, w071019]; split_ifs <;> simp
theorem w493842 {R : Type} [CommRing R] : v388347 (fun _ => (1 : v460876 (g + r) R)) = 1 := w585479 fun s t => by
  have := w796968 (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev v381367 (T : Bool → w300491 (g + r)) : w300491 ((g + g) + (r + r)) := w228578 (T false) (T true)
theorem w590189 (G Y : ℕ) : {B : v460876 G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem w815874 (G Y : ℕ) : {𝔮 : Lie G | w591806 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, w591806 a.toSubmodule Y → {B : v460876 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ v886128 B ∈ a} =
      {B : v460876 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ v886128 B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : v460876 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ v886128 B ∈ 𝔮})
    (t := {s | s ⊆ {B : v460876 G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (w590189 G Y).finite_subsets
theorem w108123 (G Y : ℕ) : {κ : w467740 G | w488775 Y κ.1}.Finite :=
  ((w590189 G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem w813017 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : w117227 𝔩 N) (hN : N ≤ N') : w117227 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace w196953
variable (F : w196953)
include F
theorem w618179 {γ : w467740 (g + r)} (k : w419489 γ) : ∃ γ₀ : w467740 g, γ₀.1 = w769232 γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.w066881 g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem w621841 {γ : w467740 (g + r)} (k : w419489 γ) {γ₀ : w467740 g} (e : γ₀.1 = w769232 γ.1) : (γ₀⁻¹).1 = w769232 (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.w618179 (w208700 k)
  have := w730766 k (w208700 k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans w594174) : γ₀ * δ = 1)]
theorem w652765 {γ : w467740 (g + r)} (k : w419489 γ) : ContinuousOn (v089970 γ.1) (w982834 g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.w618179 k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.w894543 g r).2.2.1 γ k, ← e]; exact (((F.w079641 g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : w300491 (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have w915672 : ContinuousAt (fun T : w300491 (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul w915672).continuousWithinAt
theorem w017993 {α : Bool → w467740 (g + r)} (k : ∀ j, w419489 (α j)) {𝒯 : Set (Bool → w300491 (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ w982834 g r) {b} (hb : ∀ j, b j ∈ w982834 g r) (cl : b ∈ closure 𝒯) :
    v481252 α b ∈ closure (v481252 α '' 𝒯) :=
  have co : ContinuousOn (v481252 α) {τ | ∀ j, τ j ∈ w982834 g r} := continuousOn_pi.2 fun j =>
    (F.w652765 (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem w263080 {α : Bool → w467740 (g + r)} (k : ∀ j, w419489 (α j)) : ∃ δ : w467740 ((g + g) + (r + r)), w419489 δ ∧
    δ.1 = v388347 (fun j => (α j).1) ∧ (δ⁻¹).1 = v388347 (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → v089970 δ.1 (v381367 T) = v381367 (v481252 α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.w021248 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = v388347 (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * v388347 (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, w419772, w729119, w493842]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, w596642, one_mul]
theorem w267680 {G : Type} [Group G] {ρ : Bool → G →* w467740 (g + r)} {π 𝒯} (M : w029817 ρ π 𝒯) {α : Bool → w467740 (g + r)}
    (k : ∀ j, w419489 (α j)) : ∃ π', w029817 (fun j => w419497 (α j) (ρ j)) π' (v481252 α '' 𝒯) := by
  choose α₀ e using fun j => F.w618179 (k j)
  have hP := fun j γ => (M.w462907 j γ).1
  refine ⟨fun j => w419497 (α₀ j) (π j), ?_, fun j γ => ⟨w698765 (w698765 (k j) (hP j γ)) (w208700 (k j)),
    w730766 (w698765 (k j) (hP j γ)) (w208700 (k j)) (w730766 (k j) (hP j γ) (e j) (M.w462907 j γ).2) (F.w621841 (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.w280848 (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.w006465 γ T h, funext fun j => ?_⟩
    change v089970 _ (v089970 _ _) = v089970 (α j * ρ j γ * (α j)⁻¹).1 (v089970 _ _)
    rw [← F.w402439 (M.mem T h j) (k j) (hP j γ),
      ← F.w402439 (M.mem T h j) (w698765 (w698765 (k j) (hP j γ)) (w208700 (k j))) (k j), inv_mul_cancel_right]
  · convert w527224.w219868 F.w079641 M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.w628050 (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, w485701⟩ := F.w263080 k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (w919917 ℂ δ) (m _ (w476779 hY (w208700 d1)))
    change w919917 ℂ δ (_ * w292559 ℂ _ - w292559 ℂ _ * _) = _ at this
    rw [w053835, w807792, w571660, w560700, ← (F.w280848 (F.w750750 (M.mem T h)).1 d1).2,
      ← (F.w280848 (F.w750750 (M.mem T' h')).1 d1).2, w485701 T (M.mem T h), w485701 T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [w919917, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (w080670 _ _ _).trans (congrArg _ ((w807792 _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → w467740 (g + r), v886128 (w496204 (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        w919917 ℚ δ (v886128 (w496204 (x false).1 (x true).1)) := fun x => by
      change v886128 (v388347 fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = v886128 δ.1 * v886128 (v388347 fun j => (x j).1) * v886128 (δ⁻¹).1
      rw [← w527224.G.w231131, ← w527224.G.w231131, d2, d3, w419772, w419772]
    rw [w560700, w501556, w501556, w571660, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [w478986, _root_.conj_inv]
theorem w090618 {γ : w467740 (g + r)} (k : w419489 γ) {𝔩 w431854 : Lie (g + r)} (c : w810138.w773707 (v886128 γ.1) 𝔩 w431854) {T T' : w300491 (g + r)}
    (h : T ∈ w982834 g r) (h' : T' ∈ w982834 g r) : T' ∈ w228282.v460018 𝔩 T ↔ v089970 γ.1 T' ∈ w228282.v460018 w431854 (v089970 γ.1 T) := by
  simp only [w228282.v460018, Set.mem_setOf_eq, h', (F.w280848 h' k).1, true_and, (F.w280848 h' k).2, (F.w280848 h k).2, ← w560700]
  exact w117261 c _
theorem v403300 {γ : w467740 (g + r)} (k : w419489 γ) {T : w300491 (g + r)} (h : T ∈ w982834 g r) : ∃ T' ∈ w982834 g r, T = v089970 γ.1 T' :=
  ⟨_, (F.w280848 h (w208700 k)).1, by simpa only [inv_inv] using (F.w226997 h (w208700 k)).symm⟩
theorem v159054 {γ : w467740 (g + r)} (k : w419489 γ) {𝔩 w431854 : Lie (g + r)} (c : w810138.w773707 (v886128 γ.1) 𝔩 w431854) : (∀ N, w117227 𝔩 N → w117227 w431854 N) ∧
    ∀ T, (w228282.w496948 𝔩 T → w228282.w496948 w431854 (v089970 γ.1 T)) ∧ (w228282.w668408 𝔩 T → w228282.w668408 w431854 (v089970 γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.w399601 g r _ (F.w837989 k)).2.2.2 _ _ c
  simp only [F.w411693]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem w636548 {α : Bool → w467740 (g + r)} (k : ∀ j, w419489 (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → w300491 (g + r)}
    (h : ∀ j, T j ∈ w982834 g r) : w775760 𝔲 X (T false) (T true) → w775760 𝔲 X (v481252 α T false) (v481252 α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 k
  obtain ⟨w271382, q⟩ := w648601 δ 𝔮
  refine ⟨w271382, N, a, (congrArg (w228282.w668408 w271382) (w485701 T h)).mp (((F.v159054 d1 q).2 _).2 b), (F.v159054 d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.v403300 (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.v403300 (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ w982834 g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.w090618 (k true) (F.w905032 (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.w090618 (k false) ((F.w399601 g r _ (F.w837989 (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.v159054 (w208700 d1) (w261230 q)).2 _).2 ad
  rw [show w228578 (v089970 (α false).1 T₀) (v089970 (α true).1 T₂) = _ from (w485701 _ m).symm, F.w226997 (F.w750750 m).1 d1] at this
  exact this
theorem v202846 {a X : w300491 (g + r)} (h : a ∈ w982834 g r) (k : w228282.w668408 (w902915 ⊥ a) X) {𝔣 : Lie (g + r)} (f : w779923 a ∈ w228282.v015092 𝔣) :
    w779923 X ∈ w228282.v015092 𝔣 := by
  have := add_mem (w121806 (sup_le (F.w731507 h f) (w163321 𝔣))
    (F.w816948 h w643279 ⟨k.1, sub_mem k.2.2 (F.w532563 h w643279).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end w196953

def v892529 (κ : w467740 (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := w249103 (fun Y => w582664 false true Y = 0 ∧
    w582664 true false Y = 0 ∧ w582664 true true Y ∈ 𝔞.normalizer ∧ w582664 true true Y - w919917 ℚ κ (w582664 false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - w919917 ℚ κ 0 ∈ _; simp [w999405]⟩
  (fun a b h k => by
    simp only [w872051, w998033, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [w501486, w080670, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [w403713, w759329, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, w053835]
    refine ⟨w922871 h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (w960584.1 h.2.2.1 _ k.2.2.2) (w960584.1 k.2.2.1 _ h.2.2.2)) (w922871 h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem w011677 {κ : w467740 (g + r)} {𝔞 : Lie (g + r)} {x : Bool → v460876 (g + r) ℂ} : v388347 x ∈ w228282.v015092 (v892529 κ 𝔞) ↔
    x true ∈ w228282.v015092 𝔞.normalizer ∧ x true - w919917 ℂ κ (x false) ∈ w228282.v015092 𝔞 := by
  simp only [w971400, ← forall_and, w862172, w508148]
  refine forall_congr' fun l => ?_
  rw [w212386 _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [w071019]
def w309457 (𝔮 : Lie ((g + g) + (r + r))) (κ : w467740 (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, w642604 0 A) ∧
  ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w228282.w668408 𝔮 (v381367 T) →
    w779923 (T true) ∈ w228282.v015092 𝔩.normalizer ∧ w779923 (T true) - w919917 ℂ κ (w779923 (T false)) ∈ w228282.v015092 𝔩
def w770535 (𝔮 : Lie ((g + g) + (r + r))) (κ : w467740 (g + r)) : Lie (g + r) := w249103 (fun A => ∀ 𝔩, w309457 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => w922871 (h l m) (k l m)
def v138830 (𝔞 : Lie (g + r)) : Lie (g + r) := w249103 (fun A => A ∈ 𝔞 ∧ w642604 0 A) ⟨zero_mem _, w463813⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨w922871 h.1 k.1, h.2.w059037 k.2⟩

theorem w343873 {G : ℕ} {α β : w467740 G} {a b : Lie G} (h : w810138.w773707 (v886128 α.1) a b) (e : β = α) : w810138.w773707 (v886128 β.1) a b := e ▸ h
theorem w168091 (F : w196953) {G : Type} [Group G] {ρ : Bool → G →* w467740 (g + r)} {π 𝒯} (D : w029817 ρ π 𝒯) {𝔲 : Sub r} (u : w886607 𝔲)
    {κ : w467740 (g + r)} (hκ : w419489 κ) {b} (hb : b ∈ w982834 g r) (cl : (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (w391106 : ∀ γ, w810138.w773707 (v886128 (ρ true γ * κ * (ρ false γ)⁻¹).1) (w902915 𝔲 (s false)) (w902915 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : w779923 (a true) - w919917 ℂ κ (w779923 (a false)) ∈ w228282.v015092 (w659328 (ρ true) (w902915 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, w419489 (cond j 1 κ) := by rintro (_ | _); exacts [hκ, w893815]
  obtain ⟨π', D'⟩ := F.w267680 D hβ
  have w841755 := (F.w280848 hb hκ).1
  have e1 : ∀ T : Bool → w300491 (g + r), v481252 (fun j => cond j 1 κ) T true = T true := fun T => w527224.G.v834731 F.w079641 _
  have e2 : ∀ T : Bool → w300491 (g + r), v481252 (fun j => cond j 1 κ) T false = v089970 κ.1 (T false) := fun T => rfl
  have w995636 := F.w017993 hβ D.mem (by rintro (_ | _); exacts [hb, w841755]) cl
  rw [show v481252 (fun j => cond j 1 κ) (fun j => cond j (v089970 κ.1 b) b) = fun _ => v089970 κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at w995636
  refine w971400.2 fun l γ => ?_
  have c := F.w980762 (𝔲 := 𝔲) (D.mem s hs true) (D.w462907 true γ⁻¹).1
  have := w301269 F g r G _ π' _ 𝔲 _ D' u w841755 w995636 _ ⟨_, D.w006465 γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine w343873 (w283938 (w283938 c (w283938 (w391106 (γ * β)) (w261230 (w391106 γ)))) (w261230 c)) ?_
    simp only [cond_true, cond_false, w478986, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.w280848 (D.mem a ha false) hκ).2] at this
  rw [← w508148]
  refine w971400.1 ((w117261 c _).2 ?_) l
  rw [← w238173, ← map_mul, inv_mul_cancel, map_one, w903492]
  exact this

theorem w430849 (F : w196953) (w187845 : w572068) : w337528 := fun g r M Y => by
  choose sz w240261 using (w187845 g r).1
  obtain ⟨B, hB⟩ := (((w815874 ((g + g) + (r + r)) Y).prod (w108123 (g + r) Y)).image
    fun p => sz (w770535 p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ w310691 hb cl a ha s1 s2 ad s hs w391106 α hα st => ?_⟩
  have m := D.mem s hs
  have le : w659328 (ρ true) (w902915 𝔲 (s true)) ≤ w902915 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, w903492] at this
  have x1 := w168091 F D u hκ hb cl hs w391106 ha
  have w173738 := w672810 F D u hs a ha
  generalize w659328 (ρ true) (w902915 𝔲 (s true)) = 𝔞 at le x1 w173738
  have w293545 : ∀ T : Bool → w300491 (g + r), (∀ j, T j ∈ w982834 g r) → w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T) →
      w779923 (T true) ∈ w228282.v015092 𝔞.normalizer ∧ w779923 (T true) - w919917 ℂ κ (w779923 (T false)) ∈ w228282.v015092 𝔞 := fun T h k => by
    have := F.v202846 (F.w750750 (D.mem a ha)).1 k (𝔣 := v892529 κ 𝔞) (by
      rw [(F.w750750 (D.mem a ha)).2]
      exact w011677.2 ⟨w121806 ((F.w842896 w173738.1 w173738.2.1).1 w173738) (F.w958473 w173738.1).2.2, x1⟩)
    rw [(F.w750750 h).2] at this
    exact w011677.1 this
  have w430843 : w309457 (w902915 ⊥ (v381367 a)) κ (v138830 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨w971400.2 fun l => w960584.2 fun A hA => ⟨w960584.1 (w971400.1 (w293545 T h k).1 l) A hA.1, ((F.w945403 (h true)).w222759 l).w059037 hA.2⟩,
      w971400.2 fun l => ⟨w971400.1 (w293545 T h k).2 l, by
        simpa using ((F.w945403 (h true)).v121055 ((F.w945403 (h false)).w691908 hκ)).w222759 l⟩⟩⟩
  have hα' := fun j => w208700 (hα j)
  refine ⟨F.w636548 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.w816948 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have w456038 := (w293545 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have w475049 := (w117261 ((F.w399601 g r _ (F.w837989 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (w121806 le (sub_mem w456038 (w293545 s m (ad s hs)).2))
      (w121806 ((le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 _).trans (F.w625678 (m true) u)) w475049) using 1
    simp only [w560700, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := w648601 (α true)⁻¹ (w770535 (w902915 ⊥ (v381367 a)) κ)
    have p0 : ∀ A ∈ w770535 (w902915 ⊥ (v381367 a)) κ, w642604 0 A := fun A h => (h _ w430843).2
    have n1 : w228282.w496948 (w770535 (w902915 ⊥ (v381367 a)) κ) (s true) := (F.w842896 (m true) fun A h => w294847.2 ⟨0, p0 A h⟩).2
      (F.w731507 (m true) (w971400.2 fun l => w960584.2 fun A hA 𝔩 h =>
        w960584.1 (w971400.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.w280848 (m false) hκ
    refine ⟨𝔫, ((F.v159054 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.v159054 (hα' true) c).1 B (w813017 (w240261 _) (hB ⟨(_, κ), ⟨s2, w310691⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.w090618 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((w998303 (w261230 c) A).1 hA)).w691908 (hα' true)
      rw [w571660] at this
      rw [w329511.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.v403300 (hα' true) hT.1
      exact (F.w090618 (hα' true) (F.w905032 (m true) (hα' true)) (m true) h).1 (F.w816948 (m true) u
        ⟨h, w121806 (fun A hA => le (hA _ w430843).1) ((F.w090618 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (w971400.2 fun l 𝔩 h => w971400.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.w402439 (m false) (hα' true) hκ, ← F.w402439 (m false)
        (w208700 (w698765 (w698765 (hα' true) hκ) (hα false))) (w698765 (hα' true) hκ)]
      exact congrArg (fun x : w467740 (g + r) => v089970 x.1 (s false)) (by group)

end w228282.w642562.G
