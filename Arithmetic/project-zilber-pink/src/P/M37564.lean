import P.M69297

set_option autoImplicit false
noncomputable section
namespace w399838.w682172
open w581521 w581521.w260135 w581521.w260135.W Matrix Module w581521.L
open w581521.Lie (Sub w059037)

variable {n c₀ : ℕ} {L : w148367 n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : w943200 n K}
def w761829 (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), w853093 O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ w942729 O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ w942729 O h) →
    ∀ x ∈ U, w853093 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ w942729 O h
theorem w761829.up {d : Loc L ι c₀ O β U} (s : w761829 d) (m : c ∈ O) : w761829 (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : w943200 n K) (ρ : w295602 n K →ₗ[K] Matrix ι ι K)
def w997872 (g : w427199 n K) (h : Matrix ι ι K) : Prop := w853093 O g ∧ w853093 O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def w536022 (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ w997872 O U V ρ g h ∧ w997872 O U V ρ g' h'
def w046264 (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def w669806 (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, w853093 O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, w536022 O U V ρ (s j) (s' j)) → (∀ h h', w536022 O U V ρ h h' → ∃ j, w046264 O c ((1 - E) * (s' j * h) * E) ∧
    w046264 O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, w853093 O (ρ x) → w046264 O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem w997872.mul {g g' h h'} (p : w997872 O U V ρ g h) (q : w997872 O U V ρ g' h') : w997872 O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem w997872.v122109 : w997872 O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def w382937 (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | w997872 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ w997872 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨w997872.v122109, w997872.v122109⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem w880509 {d : Loc L ι c₀ O β U} (s : d.w591806) : (w382937 d).w591806 := fun Γ _ a b ⟨π, w837908, e⟩ x p q =>
  have l : d.Γ ≤ (w382937 d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, w837908, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem w691462 (d : Loc L ι c₀ O β U) : w761829 (w382937 d) ↔ w669806 O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (w382937 d).Γ, w536022 O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', w536022 O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (w382937 d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def w595371 (A : w427199 n K) : w943200 n K := LinearMap.ker A.mulVecLin
theorem w064648 : Function.Surjective (w595371 : w427199 n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [w595371, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def w056596 (Z 𝔢 𝔰 𝔱 : w943200 n K) (e : Fin n → w427199 n K) (ρ : w295602 n K →ₗ[K] Matrix ι ι K) (f : Fin n → w295602 n K) : Prop :=
  (w922546 L 𝔢 ∧ w922546 L U ∧ w922546 L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, w697109 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, w697109 L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, w697109 L a (Z ⊔ 𝔢 ⊔ 𝔰) → w697109 L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, w853093 O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, w697109 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ w055914 L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (w059037 L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (w231743 O x → w853093 O (β • ρ x)) ∧ ((∀ a ∈ U, w853093 O (ρ a) → (ρ x * ρ a).trace ∈ O) → w853093 O (β • ρ x))) ∧
  w669806 O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, w231743 O a → x ⬝ᵥ w825663 L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def w760293 (p : K × K) : Prop := ∃ (u z e s t : w427199 n K) (ε : Fin n → w427199 n K) (r : Fin n → Matrix ι ι K) (f : Fin n → w295602 n K),
  w056596 c₀ L O p.1 p.2 (w595371 u) (w595371 z) (w595371 e) (w595371 s) (w595371 t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def w389865 (p : K × K) : Prop := ∃ (U : w943200 n K) (d : Loc L ι c₀ O p.1 U), w761829 (w382937 d) ∧
  ∃ x ∈ U, (∀ a ∈ U, w231743 O a → x ⬝ᵥ w825663 L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem w691979 {A E : w427199 n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem w332823 [CharZero K] {p : K × K} : w760293 c₀ L ι O p ↔ w389865 c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, w603827⟩, w560602, ⟨w531508, w142267, a7, w955566, w595379⟩, w747348, w583709, w462446, w810668⟩
    refine ⟨_, ⟨w595371 z, w595371 e, w595371 s, ε, _, ⊥, ⟨⟨w653197 a1.1, w653197 a1.2.1, w653197 a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, w560602⟩,
      ⟨⟨⟨w531508.1, w531508.2.1⟩, w531508.2.2⟩, w142267, _, a7, w955566, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (w595379 x m)⟩, w747348, w583709,
      fun γ m => Subgroup.mem_bot.1 m ▸ w997872.v122109⟩, (w691462 _).2 w462446, w810668⟩
    obtain ⟨a, rfl⟩ := w603827 x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← w531508.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [w691979 h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, w462446, w810668⟩
    rw [w691462] at w462446
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, w560602⟩, ⟨w531508, w142267, T, a7, w955566, w595379⟩, w747348, w583709, w277002⟩ := d
    obtain ⟨f, f1, f2⟩ := w377791 (S := {z ∈ Z | w873665 c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [w873665, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [w611040]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := w064648 U
    obtain ⟨z, rfl⟩ := w064648 Z
    obtain ⟨e, rfl⟩ := w064648 E
    obtain ⟨s, rfl⟩ := w064648 S
    obtain ⟨t, rfl⟩ := w064648 T
    have w620636 := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (w595379 x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨w567578 a1.1, w567578 a1.2.1, w567578 a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, w560602, ⟨⟨w531508.idem, w531508.ortho, w531508.complete⟩, w142267, a7, w955566, w620636⟩, w747348, w583709, w462446, w810668⟩
    obtain ⟨a, h⟩ := w620636 _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, w531508.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (w531508.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((w691979 k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem w389865.v791575 {u u' : K} (a : u ∈ O) (b : u' ∈ O) : w389865 c₀ L ι O (β, y) → w389865 c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end w399838.w682172
