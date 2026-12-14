import P.M57706
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem w971400 {𝔩 : Lie g} {Y : v460876 g ℂ} : Y ∈ w228282.v015092 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := w713244 (U := 𝔩.toSubmodule)
theorem w819045 {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : v460876 g ℂ} (y : Y ∈ w228282.v015092 𝔩) : Y ∈ w228282.v015092 𝔨 := w971400.2 fun l => h (w971400.1 y l)
theorem w382815 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : w228282.toC A ∈ w228282.v015092 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w122610 {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : v460876 g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (w228282.toC A) ∈ V) {Y : v460876 g ℂ} (y : Y ∈ w228282.v015092 𝔩) : φ Y ∈ V := w983115 (U := 𝔩.toSubmodule) φ V h Y y
theorem w590988 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem w474207 (A : v460876 g₀ ℚ) : w228282.toC (up f A) = up f (w228282.toC A) := w383175 (Rat.castHom ℂ) A
theorem w215593 (l : ℂ →ₗ[ℚ] ℚ) (Y : v460876 g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← w143972 (Rat.castHom ℂ), ← transpose_map]
  exact (w642562.G.w944517 l _ _).trans (congrArg (· * _) (w642562.G.w978221 l _ _))
theorem w651348 (hf : Function.Injective f) {𝔩 : Lie g₀} {A : v460876 g ℚ} : A ∈ w860810 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := w249103 (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, w972818.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (w759210 a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (w642625 c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, w922871 x y, by rw [w347699 hf, w347699 hf, w548546]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem w737639 (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : v460876 g ℂ} :
    Y ∈ w228282.v015092 (w860810 f 𝔩) ↔ ∃ Y₀ ∈ w228282.v015092 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => w971400.2 fun l => (w651348 hf).2 ⟨_, w971400.1 x l, by rw [e, w215593]⟩⟩
  obtain ⟨a, x, e⟩ := w122610 .id ((w228282.v015092 𝔩).map (w795360 ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (w651348 hf).1 hA
    exact ⟨_, w382815 x, (w474207 a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem w183696 : w335341 := fun g₀ g r f hf => ⟨w510709 hf, fun R _ => ⟨w344922 hf, w241379 f, fun j => by
    ext a; simp [low, v133105, ih, one_apply, Pi.single_apply]⟩, fun R _ => w865639 f,
  fun _ => ⟨fun _ => w651348 hf, fun _ => w737639 hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem v041526 {A : v460876 g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := w249103 (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, w922871 x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (w922871 y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem w908449 {Y : v460876 g ℂ} : Y ∈ w228282.v015092 (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ w228282.v015092 𝔞, Y - a ∈ w228282.v015092 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (w819045 le_sup_left x) (w819045 le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (w122610 .id (w228282.v015092 𝔞 ⊔ w228282.v015092 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (v041526 h).1 hA
    exact Submodule.mem_sup.2 ⟨_, w382815 x, _, w382815 y, (w642562.G.w683034 _ _).symm.trans (by simp [w228282.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def w541791 (f : Fin g₀ → Fin g) (A : v460876 g₀ R) : v460876 g R := up f A + (1 - up f 1)
theorem w675653 : w541791 f (1 : v460876 g₀ R) = 1 := by simp [w541791]
theorem w504422 {S : Type} [CommRing S] (φ : R →+* S) (A : v460876 g₀ R) : (w541791 f A).map φ = w541791 f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [w541791, map_add, map_sub, map_one]
  exact congrArg₂ _ (w383175 φ A) (congrArg _ ((w383175 φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem w442485 (A B : v460876 g₀ R) : w541791 f A * up f B = up f (A * B) := by simp [w541791, add_mul, sub_mul, w347699 hf]
theorem w225463 (A B : v460876 g₀ R) : up f A * w541791 f B = up f (A * B) := by simp [w541791, mul_add, mul_sub, w347699 hf]
theorem w709362 (A B : v460876 g₀ R) : w541791 f A * w541791 f B = w541791 f (A * B) := by
  rw [w541791, add_mul, sub_mul, w225463 hf, w225463 hf]; simp [w541791]
theorem w124977 {A : v460876 g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : w541791 f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (w541791 f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [w541791, w065356, add_mul, sub_mul, w559721 (w670470 f)]
  rw [e, add_mul, sub_mul, w225463 hf, w225463 hf, h, w541791, mul_add, mul_sub, w884026 (w241379 f), w884026 (w241379 f)]
  simp
theorem w432126 : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (v385319 g₀ r R + pp g₀ r R) = v385319 g r R + pp g r R := by rw [w080527, w080527, w204390, w432836]
  rwa [w759210, w437514 hf, add_right_inj] at a
variable {n : v460876 (g + r) R} {A : v460876 (g₀ + r) R} {c : R} (k : w642604 0 n)
include k
theorem w962821 (o : (v133105 R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * v385319 g₀ r R = c • v385319 g₀ r R) :
    up (ih r f) A * n = c • (v385319 g r R * n) := by
  have e : up (ih r f) 1 * n = v385319 g r R * n := by
    rw [v288430, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← w347699 (w510709 hf), mul_assoc, e, ← mul_assoc, w554895 (w689079 hf), hA, w642625, w437514 hf, smul_mul_assoc]
theorem w469270 (o : n * v133105 R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [v288430, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← w347699 (w510709 hf), ← mul_assoc, e, mul_assoc, w967097 (w689079 hf), hA, w642625, w432126 hf, mul_smul_comm]
end

def w146726 (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, w642604 0 n ∧ v385319 g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (v133105 ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * v133105 ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 w557982 : Lie (g + r)}
include hf
theorem w543863 (h : w146726 f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, w155687 A) :
    ∀ a ∈ w860810 (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (w651348 (w510709 hf)).1 x
  obtain ⟨c, k⟩ := w642562.G.w294847.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [w962821 hf h1 h3 k.2, w469270 hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem w635354 {𝔩 : Lie g₀} {N : ℕ} (h : w591806 𝔩.toSubmodule N) : w591806 (w860810 f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (w651348 hf).1 hA
  change w795360 ℚ f a ∈ _
  refine w590988 _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(w651348 hf).2 ⟨_, y, rfl⟩, up f B, w579304 hf b, w383175 (Int.castRingHom ℚ) B⟩
theorem v208596 (h : w146726 f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, w155687 A) {N : ℕ} (s : w117227 𝔞 N) (s' : w591806 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, w155687 A) ∧ w117227 𝔮 N ∧ ∀ Y, Y ∈ w228282.v015092 𝔮 ↔ ∃ A ∈ w228282.v015092 𝔞, Y - up (ih r f) A ∈ w228282.v015092 𝔫 := by
  have b := w543863 hf h ha
  have hi := w510709 (r := r) hf
  refine ⟨w860810 (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (w908449 b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (w737639 hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (v041526 b).1 hA
    obtain ⟨a, x, rfl⟩ := (w651348 hi).1 x'
    obtain ⟨c, k⟩ := w642562.G.w294847.1 (ha a x)
    exact w642562.G.w294847.2 ⟨_, by simpa using (w301186 hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨w541791 (ih r f) δ.1, w124977 hi δ.2⟩ : w467740 (g + r))⁻¹ = ⟨w541791 (ih r f) δ⁻¹.1, w124977 hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((w709362 hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans w675653)))
    have w150603 : ∀ A : v460876 (g₀ + r) ℤ, v886128 (w541791 (ih r f) A) = w541791 (ih r f) (v886128 A) := w504422 (Int.castRingHom ℚ)
    refine ⟨⟨w541791 (ih r f) δ.1, w124977 hi δ.2⟩, w642562.G.w257371.2 ?_, fun A hA => ?_⟩
    · rw [← w437514 hf]; exact (w442485 hi _ _).trans (congrArg _ (w642562.G.w257371.1 hδ))
    simp only [inv, w150603]
    obtain ⟨_, x', y⟩ := (v041526 b).1 hA
    obtain ⟨a, x, rfl⟩ := (w651348 hi).1 x'
    rw [← add_sub_cancel (w795360 ℚ (ih r f) a) A]
    refine add_mem (w590988 _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((w651348 hi).2 ⟨_, x, rfl⟩), up _ B, w579304 hi b, ?_⟩
      exact (w383175 (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← w225463 hi, ← w442485 hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := w860810 (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : w541791 (ih r f) (v886128 δ.1) * n = n := by
        rw [w541791, add_mul, sub_mul, w962821 (A := v886128 δ.1) hf h1 h3 ((w642562.G.w862482 hδ).trans (one_smul _ _).symm),
          w962821 hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, w541791, mul_add, mul_sub, w469270 (A := v886128 δ⁻¹.1) hf h1 h4 ((w642562.G.w596382 (w642562.G.w208700 hδ)).trans (one_smul _ _).symm),
        w469270 hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (w737639 hi).1 x
    exact ⟨a', x', y⟩
end

def v725549 (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem w481564 {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (v725549 f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [v725549, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem w970872 (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (v725549 f) ∘ w642562.w899098 (g := g₀) (r := r) b = w642562.w899098 b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, v725549, w642562.w899098, w573246, -Fin.natAdd_eq_addNat]
theorem w582559 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : v460876 (g₀ + r) R) :
    up (ih (r + r) (v725549 f)) (w496204 A B) = w496204 (up (ih r f) A) (up (ih r f) B) := by
  simp only [w266914, w759210, w204390, w970872]
theorem w843900 {R : Type} [CommRing R] {A B A' B' : v460876 (g + r) R} (e : w496204 A B = w496204 A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem w542924 {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : v460876 G ℚ} (a : X * v133105 ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * v133105 ℚ (F ∘ Fin.natAdd g₀) = 0) : X * v133105 ℚ F = 0 := by
  rw [← w945820, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← w335025 g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem w446305 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : w146726 f 𝔫) (b : Bool) :
    w146726 (r := r + r) (v725549 f) (w860810 (w642562.w899098 b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (w651348 (w815024 b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : v460876 (g + r) ℚ, n * v133105 ℚ (Fin.castAdd r ∘ f) = 0 →
      up (w642562.w899098 b) n * v133105 ℚ (Fin.castAdd (r + r) ∘ v725549 f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ v725549 f) ∘ Fin.castAdd g₀ = w642562.w899098 false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [v725549, w642562.w899098, w573246, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ v725549 f) ∘ Fin.natAdd g₀ = w642562.w899098 true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [v725549, w642562.w899098, w573246, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (w642562.w899098 b) n * v133105 ℚ (w642562.w899098 b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← w945820, up, Matrix.mul_assoc, ← Matrix.mul_assoc (v133105 ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [w344922 (w815024 _), w418196 w316459, w418196 fun x y => (w316459 y x).symm, Matrix.mul_assoc, e]
    exact w542924 (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨w336246 h1.1, by rw [w554895 (w082773 b), h1.2, zero_smul, zero_smul, w972818]⟩, (w651348 (w815024 b)).2 ⟨_, h2, by
    rw [w969948 (w082773 b), w504750 (w082773 b), w759210]⟩, ?_, key n h4⟩
  simpa [w065356] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem w193539 {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 w557982 : Lie (g + r)} (h : w146726 f 𝔫) (h' : w146726 f w557982)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, w155687 A) {N : ℕ} (s : w117227 𝔞 N) (t : w591806 𝔫.toSubmodule N)
    (t' : w591806 w557982.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, w155687 A) ∧ w117227 𝔮 N ∧
      ∀ Y' Y : v460876 (g + r) ℂ, w496204 Y' Y ∈ w228282.v015092 𝔮 ↔ ∃ A' A : v460876 (g₀ + r) ℂ, w496204 A' A ∈ w228282.v015092 𝔞 ∧
        Y' - up (ih r f) A' ∈ w228282.v015092 w557982 ∧ Y - up (ih r f) A ∈ w228282.v015092 𝔫 := by
  have b : ∀ a ∈ w860810 (w642562.w899098 false) w557982, ∀ n ∈ w860810 (w642562.w899098 true) 𝔫, a * n - n * a ∈ w860810 (w642562.w899098 true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (w651348 (w815024 _)).1 x
    obtain ⟨n, -, rfl⟩ := (w651348 (w815024 _)).1 y
    rw [w231455 w316459, w231455 fun x y => (w316459 y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := v208596 (r := r + r) (𝔫 := w860810 (w642562.w899098 false) w557982 ⊔ w860810 (w642562.w899098 true) 𝔫) (w481564 hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (v041526 b).1 y
    obtain ⟨a1, a2, a3, w560602⟩ := w446305 h' false a x
    obtain ⟨w747348, w583709, w462446, w810668⟩ := w446305 h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add w747348, (v041526 b).2 ⟨_, a2, by convert w583709 using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, w462446, add_zero], by rw [Matrix.add_mul, w560602, w810668, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (v041526 b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (w635354 (w815024 _) t' x)) (Submodule.span_mono ?_ (w635354 (w815024 _) t y))
    · exact fun _ w => ⟨le_sup_left (b := w860810 (w642562.w899098 true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := w860810 (w642562.w899098 false) w557982) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (w908449 b).2
    ⟨_, (w737639 (w815024 _)).2 ⟨_, y', rfl⟩, (w737639 (w815024 _)).2 ⟨_, y, by
      simp only [w582559]; simp only [w266914, w548546]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, w223984, y2⟩ := (w908449 b).1 y
  obtain ⟨n', y', rfl⟩ := (w737639 (w815024 _)).1 w223984
  obtain ⟨n, y, w⟩ := (w737639 (w815024 _)).1 y2
  have hi := w510709 (r := r + r) (w481564 hf)
  have w247127 : up (ih (r + r) (v725549 f)) A = w496204 (Y' - n') (Y - n) := by
    simp only [w266914, w548546] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (v725549 f)) (1 : v460876 _ ℂ) = w496204 (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← w582559, w496204, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have w187560 : up (ih (r + r) (v725549 f)) A = w496204 (up (ih r f) ((v133105 ℂ (ih r f))ᵀ * (Y' - n') * v133105 ℂ (ih r f)))
      (up (ih r f) ((v133105 ℂ (ih r f))ᵀ * (Y - n) * v133105 ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← w347699 hi, ← w347699 hi, w247127, o]
    simp only [w266914, add_mul, mul_add, w347699 (w815024 _), w231455 w316459, w231455 fun x y => (w316459 y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := w843900 (w247127.symm.trans w187560)
  rw [← w582559] at w187560
  exact ⟨_, _, w143355 hi w187560 ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end w228282.w580425
