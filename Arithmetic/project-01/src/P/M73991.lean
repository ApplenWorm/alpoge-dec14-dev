module
public import P.M85616
public import P.M05911

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w308576

open MvPolynomial v160468 Matrix w439130.v587466 w141474

def v246334 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
    {k : Type} [Field k] {ρ : F.v760493 k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : w970956 ρ h T) (b : Fin g) (c : F.w069212) : w208618 (v108557 K h) F.coord :=
  letI := P.algebra
  P.w335355.w452204 b (w475831 (v108557 K h) F.w867504 F.origin c) *
    ((w475831 (v108557 K h) F.w867504 F.origin c)⁻¹ : (w208618 (v108557 K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}

private theorem w423044 {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem w522513 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : w689945 F B)
    (a : Fin g) : IsUnit (π.v668546 a) := by
  unfold w689945.v668546 w678951
  split_ifs
  exacts [isUnit_one, π.w401934]

def w600619 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : w689945 F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.w382116.w810337 π.base a j / algebraMap B K (π.v668546 a)

private theorem w471374 {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : w689945 F B) (ι : E → F.w400530) (e : E) (a : Fin g) :
    algebraMap B K (w476194 π ι e a) = ∑ j, w600619 π a j * F.w526046 (ι e) j := by
  obtain ⟨u, hu⟩ := w522513 π a
  have hw : algebraMap B K (Ring.inverse (π.v668546 a)) = (algebraMap B K (π.v668546 a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.w382116.volume *
      ((Matrix.of fun i j => F.w526046 (π.base i) j).updateRow a (F.w526046 (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.w414413, π.w382116.w171474, π.w877620]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [w476194, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, w423044,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w600619, w126505.w810337, π.w877620]
  ring

private theorem w910200 {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem w658517 {k : Type} [Field k] {ρ : F.v760493 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : w970956 ρ h T) (a : Fin g) (z : w208618 (v108557 K h) F.coord) :
    (letI := P.algebra; (P.w335355.w452204 a z : K)) = ∑ j, w600619 P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (v108557 K h) K (P.patch.v668546 a) ≠ 0 := ((w522513 P.patch a).map _).ne_zero
  simp only [w126505.field, w910200, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [w600619, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem w213412 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def w310270 {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem w226854 {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (w557112 : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ w557112]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem w693784 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem w048282 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, w693784]

private theorem w699419 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem w392737 {k : Type} [Field k] {ρ : F.v760493 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : w970956 ρ h T) (b : Fin g) (c : F.w069212) :
    (v246334 P b c : K) = ∑ l, w600619 P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.w335355.w452204 b (w475831 (v108557 K h) F.w867504 F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [w658517, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show w600619 P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem w243936 (h₁ : w681029) (h₂ : w219898) : w520367 := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ w799002
  letI := P.algebra
  refine ⟨{ η := w476194 P.patch ι, det_eq := ?_, ℓ := v246334 P, sub_mem := ?_, w122511 := ?_ }, rfl⟩
  · intro I
    rw [w799002.2.1 I]
    exact h₁ R K g F (v108557 K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := w699419 (P.w335355.w452204 b) (w475831 (v108557 K h) F.w867504 F.origin c)
      (w475831 (v108557 K h) F.w867504 F.origin c')
    change P.w335355.red (v246334 P b c) - P.w335355.red (v246334 P b c') ∈ P.w335355.overlap c c'
    rw [← map_sub, show v246334 P b c - v246334 P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((w475831 (v108557 K h) F.w867504 F.origin c : w208618 (v108557 K h) F.coord) *
          ↑(w475831 (v108557 K h) F.w867504 F.origin c')⁻¹) ∈ P.w335355.w360106 c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.w335355.w688714 c c' (P.w335355.w995902 b c' _ (P.w335355.w851562 c' _ hx)) using 1
      exact (P.w335355.w056959 b _).symm
    · have hy : ((w475831 (v108557 K h) F.w867504 F.origin c' : w208618 (v108557 K h) F.coord) *
          ↑(w475831 (v108557 K h) F.w867504 F.origin c)⁻¹) ∈ P.w335355.w360106 c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.w335355.w132310 c c' (P.w335355.w851562 c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, w299620, w718943⟩ := w799002.2.2 f i
    have hle : v108557 K (F.den o) ≤ v108557 K h := (w413189 R K F.injective h hh).2 _ ho
    have w083319 : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.w384605 f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : v108557 K h), d c (algebraMap (v108557 K h) K b) =
        algebraMap (v108557 K h) K ((P.patch.w802952 f).part i b) :=
      fun c => h₂ R K g F (v108557 K h) P.patch f i (d c) w083319 (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ w667821 (v108557 K (F.den o)) F.coord c, w ∈ w667821 (v108557 K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact w834210 F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (w667821 (v108557 K h) F.coord c) (⟨b, hle b.2⟩ : v108557 K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have w003287 : ∀ c a, d c (F.coord a / F.coord c) ∈ w667821 (v108557 K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have w796801 : ∀ c, ∀ z ∈ w208618 (v108557 K h) F.coord, d c z ∈ w208618 (v108557 K h) F.coord := by
      intro c
      refine w213412 (B := v108557 K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.w867504 c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ w208618 (v108557 K h) F.coord := w106943 _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ w208618 (v108557 K h) F.coord :=
          fun x => w550644 _ _ c (w003287 c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ w208618 (v108557 K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ w208618 (v108557 K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((w475831 (v108557 K h) F.w867504 F.origin a *
        (w475831 (v108557 K h) F.w867504 F.origin c)⁻¹ : (w208618 (v108557 K h) F.coord)ˣ) :
          w208618 (v108557 K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.w867504 _)
    have w502249 : ∀ c, ∀ x ∈ w667821 (v108557 K h) F.coord c, ∃ w ∈ w709580 (v108557 K h)
        (w475831 (v108557 K h) F.w867504 F.origin) c, (w : K) = x := by
      intro c x hx
      have w428092 : w667821 (v108557 K h) F.coord c ≤ (w709580 (v108557 K h)
          (w475831 (v108557 K h) F.w867504 F.origin) c).map (w208618 (v108557 K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (w428092 hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.w069212 → Derivation ℤ (w208618 (v108557 K h) F.coord) (w208618 (v108557 K h) F.coord) :=
      fun c => w310270 (w208618 (v108557 K h) F.coord) (d c) (w796801 c)
    let w801339 : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.w526046 (P.patch.base i) j
    let w375998 : Matrix (Fin g) (Fin g) (v108557 K h) :=
      Matrix.of fun i a => w476194 P.patch id (P.patch.base i) a
    have w870936 : IsUnit w375998.det := by
      rw [h₁ R K g F (v108557 K h) P.patch hg P.patch.base, ← P.patch.w414413]
      exact P.patch.w401934
    have w076243 : w375998.map (algebraMap (v108557 K h) K) = w801339 * (w600619 P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, w375998, w801339, Matrix.mul_apply, transpose_apply]
      rw [w471374]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (w375998⁻¹).map (algebraMap (v108557 K h) K) = (w375998.map (algebraMap (v108557 K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ w870936, Matrix.map_one _ (map_zero _) (map_one _)]
    let w839467 : Matrix (Fin g) (Fin g) (v108557 K h) := fun i i' =>
      ⟨F.w526046 (P.patch.base i) ⬝ᵥ v *ᵥ F.w526046 (P.patch.base i'), hle (w299620 o _ _)⟩
    have hX : w839467.map (algebraMap (v108557 K h) K) = w801339 * v * w801339ᵀ := by
      ext i i'
      show F.w526046 (P.patch.base i) ⬝ᵥ v *ᵥ F.w526046 (P.patch.base i') = _
      simp only [w801339, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (v108557 K h) := w375998⁻¹ * w839467 * (w375998⁻¹)ᵀ
    have hv' : (w600619 P.patch)ᵀ * v'.map (algebraMap (v108557 K h) K) * w600619 P.patch = v := by
      have w401108 : IsUnit (w375998.map (algebraMap (v108557 K h) K)).det := by
        have := w870936.map (algebraMap (v108557 K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (v108557 K h) K) = (w375998.map (algebraMap (v108557 K h) K))⁻¹ *
          (w801339 * v * w801339ᵀ) * ((w375998.map (algebraMap (v108557 K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [w076243] at w401108 ⊢
      exact w226854 _ w801339 _ v rfl w401108
    have hℓ := w392737 P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.w335355.w360106 c at hz
      change d' c z ∈ P.w335355.w360106 c
      rw [P.standard.2.2.1] at hz ⊢
      refine w213412 (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.w802952 f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := w502249 c _ (w003287 c a)
        have w959680 : d' c ((w475831 (v108557 K h) F.w867504 F.origin a *
            (w475831 (v108557 K h) F.w867504 F.origin c)⁻¹ : (w208618 (v108557 K h) F.coord)ˣ) :
              w208618 (v108557 K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [w959680]
        exact hw
    · apply Subtype.ext
      have w380085 : P.w335355.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.w335355.origin z - ∑ a, ∑ b,
        v' a b • (v246334 P b c * P.w335355.w452204 a z) : w208618 (v108557 K h) F.coord) : K)
      rw [w380085, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← w048282]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (v108557 K h) K (v' a b) * ((v246334 P b c : K) * (P.w335355.w452204 a z : K))
      rw [hℓ b c, w658517]
      rfl
    · have hη : ∀ e, (algebraMap (v108557 K h) K) ∘ w476194 P.patch ι e =
          w600619 P.patch *ᵥ F.w526046 (ι e) :=
        fun e => funext fun a => w471374 P.patch ι e a
      have w495259 : ∀ w : Fin g → v108557 K h, (algebraMap (v108557 K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (v108557 K h) K) *ᵥ ((algebraMap (v108557 K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (v108557 K h) K (2 ^ g * algebraMap R (v108557 K h) (Λ.t a) ^ 2 *
          (w476194 P.patch ι e ⬝ᵥ v' *ᵥ w476194 P.patch ι e')) =
        algebraMap (v108557 K h) K (∑ c, algebraMap R (v108557 K h) (Λ.R a e e' c) *
          (P.patch.w802952 f).part i (algebraMap R (v108557 K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, w495259, hη, hη,
        w693784, hv', ← IsScalarTower.algebraMap_apply, w718943 a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end w439130.w611278.w960669.w308576
