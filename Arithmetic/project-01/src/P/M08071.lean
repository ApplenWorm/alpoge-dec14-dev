module
public import P.M85616

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w308576

open MvPolynomial v160468 Matrix w439130.v587466 w141474 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}

private theorem w347247 (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ w208618 R y) : x ∈ w208618 B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def w705601 {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ w208618 R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem w705601.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : w705601 y h x)
    (hx' : w705601 y h x') : w705601 y h (x + x') := by
  obtain ⟨M, hM, w646646⟩ := hx
  obtain ⟨N, hN, w595136⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [w646646 h0, w595136 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((w208618 R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((w208618 R y).algebraMap_mem h) _) hN)

private theorem w705601.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : w705601 y h x)
    (hx' : w705601 y h x') : w705601 y h (x * x') := by
  obtain ⟨M, hM, w646646⟩ := hx
  obtain ⟨N, hN, w595136⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [w646646 h0, w595136 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem w705601.v850030 {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ w208618 R y) :
    w705601 y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem w204081 {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ w208618 (v108557 K h) y) : w705601 y h x := by
  have hbase : ∀ b ∈ v108557 K h, w705601 y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact w705601.v850030 (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact w705601.v850030 ((w208618 R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact w705601.v850030 (w106943 R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem w627379 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : w689945 F B) (c : F.w400530) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ w208618 B F.coord) ∧
      (∀ m, V m ∈ w208618 R F.coord) ∧ ∀ j, F.w526046 c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.w382116.gradient F.origin c
  rw [π.w877620] at hgr
  have hy : F.coord F.origin ≠ 0 := F.w867504 F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ w208618 B F.coord) ∧
      (∀ m, V m ∈ w208618 R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.w526046 c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.w526046 c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v w573381 =>
    obtain ⟨w, hw, a, b, rfl⟩ := w573381
    have hw' : w / F.coord F.origin ^ 2 ∈ w208618 B F.coord := (w342159 B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (w106943 B _ a F.origin))
      · exact mul_mem hw' (w106943 B _ b F.origin)
    · cases t
      · exact w106943 R _ b F.origin
      · exact w106943 R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ w573381 hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := w573381
    obtain ⟨κ', _, U', V', hU', hV', w534835⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, w534835 j]
    rfl
  | smul r v _ w573381 =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := w573381
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((w208618 B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem w692154 {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : w689945 F B) (L : Fin g → w208618 B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.v668546 i) * ev (L i v) = π.w382116.field π.base i v) {E : Type}
    (ι : E → F.w400530) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → w208618 B F.coord)
    (hrep : ∀ j, F.w526046 (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (w476194 π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.v668546 a) := by
    unfold w689945.v668546 w678951
    split_ifs
    · exact isUnit_one
    · exact π.w401934
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, w476194, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.w382116.field π.base a f =
      ∑ j, π.w382116.w810337 π.base a j * F.deriv j f := fun f => by
    rw [π.w382116.w701315, ← π.w382116.w292573]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.v668546 a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.w382116.w810337 π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.w382116.w982166 π.base a (ι e)
  rw [π.w877620, π.w414413] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem w524586 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : w689945 F B} {𝒟 : w857924 F B T} (hs : π.w141924 𝒟) (c : F.w069212) :
    𝒟.pole c = 𝒟.red ↑(w475831 B F.w867504 F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (v108557 K h) T] [CommRing T']
  [Algebra (v108557 K h') T']

private theorem w523867 {w052118 w059003 : Type} [CommRing w052118] [Algebra T w052118] [CommRing w059003]
    [Algebra T' w059003] {n n' : ℕ}
    {𝒟 : w194980 g n n' F.w069212 (v108557 K h) (w208618 (v108557 K h) F.coord) T w052118}
    {w767104 : w194980 g n n' F.w069212 (v108557 K h') (w208618 (v108557 K h') F.coord) T' w059003}
    (hb : 𝒟.base = algebraMap (v108557 K h) T) (hb' : w767104.base = algebraMap (v108557 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(w475831 (v108557 K h) F.w867504 F.origin c)⁻¹)
    (hp' : ∀ c, w767104.pole c = w767104.red ↑(w475831 (v108557 K h') F.w867504 F.origin c)⁻¹)
    (ψ : 𝒟.w556910 w767104)
    (hc : ∀ r, ψ.w830426 (algebraMap (v108557 K h) T (algebraMap R _ r)) =
      algebraMap (v108557 K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ w208618 R F.coord) (h₁ : x ∈ w208618 (v108557 K h) F.coord)
    (h₂ : x ∈ w208618 (v108557 K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = w767104.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(w475831 (v108557 K h) F.w867504 F.origin c)⁻¹) =
      w767104.red ↑(w475831 (v108557 K h') F.w867504 F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.w560113]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(w475831 (v108557 K h) F.w867504 F.origin c)) =
      w767104.red ↑(w475831 (v108557 K h') F.w867504 F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := w767104.red ↑(w475831 (v108557 K h') F.w867504 F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : w208618 (v108557 K h) F.coord) =
        ↑(w475831 (v108557 K h) F.w867504 F.origin a) *
          ↑(w475831 (v108557 K h) F.w867504 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.w867504 F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : w208618 (v108557 K h') F.coord) =
        ↑(w475831 (v108557 K h') F.w867504 F.origin a) *
          ↑(w475831 (v108557 K h') F.w867504 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.w867504 F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : w208618 (v108557 K h) F.coord) =
        algebraMap (v108557 K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : w208618 (v108557 K h') F.coord) =
        algebraMap (v108557 K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.w539188, w767104.w539188, ψ.w333324, hb, hb', hc]
  | add x x' hx hx' ihx w318286 =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : w208618 (v108557 K h) F.coord) =
        ⟨x, w347247 (v108557 K h) hx⟩ + ⟨x', w347247 (v108557 K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : w208618 (v108557 K h') F.coord) =
        ⟨x, w347247 (v108557 K h') hx⟩ + ⟨x', w347247 (v108557 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (w347247 (v108557 K h) hx) (w347247 (v108557 K h') hx), w318286 (w347247 (v108557 K h) hx') (w347247 (v108557 K h') hx')]
  | mul x x' hx hx' ihx w318286 =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : w208618 (v108557 K h) F.coord) =
        ⟨x, w347247 (v108557 K h) hx⟩ * ⟨x', w347247 (v108557 K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : w208618 (v108557 K h') F.coord) =
        ⟨x, w347247 (v108557 K h') hx⟩ * ⟨x', w347247 (v108557 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (w347247 (v108557 K h) hx) (w347247 (v108557 K h') hx), w318286 (w347247 (v108557 K h) hx') (w347247 (v108557 K h') hx')]

private theorem w360680 {w052118 w059003 : Type} [CommRing w052118] [Algebra T w052118] [CommRing w059003]
    [Algebra T' w059003] {n n' : ℕ} {π : w689945 F (v108557 K h)} {π' : w689945 F (v108557 K h')}
    {𝒟 : w194980 g n n' F.w069212 (v108557 K h) (w208618 (v108557 K h) F.coord) T w052118}
    {w767104 : w194980 g n n' F.w069212 (v108557 K h') (w208618 (v108557 K h') F.coord) T' w059003}
    (hb : 𝒟.base = algebraMap (v108557 K h) T) (hb' : w767104.base = algebraMap (v108557 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(w475831 (v108557 K h) F.w867504 F.origin c)⁻¹)
    (hp' : ∀ c, w767104.pole c = w767104.red ↑(w475831 (v108557 K h') F.w867504 F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (v108557 K h) K (π.v668546 i) * (𝒟.w452204 i v : K) =
      π.w382116.field π.base i v)
    (hf' : ∀ i v, algebraMap (v108557 K h') K (π'.v668546 i) * (w767104.w452204 i v : K) =
      π'.w382116.field π'.base i v) (ψ : 𝒟.w556910 w767104)
    (hc : ∀ r, ψ.w830426 (algebraMap (v108557 K h) T (algebraMap R _ r)) =
      algebraMap (v108557 K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.w400530) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.w830426 (algebraMap (v108557 K h) T (w476194 π ι e i))) =
      fun i => algebraMap (v108557 K h') T' (w476194 π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := w627379 π (ι e)
  choose N hN w595136 using fun m => w204081 F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have w921091 : H ∈ w208618 R F.coord := (w208618 R F.coord).algebraMap_mem h
  have w728376 : ∀ m, H ^ M * U m ∈ w208618 R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem w921091 _) (hN m)
  have w646646 : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => w595136 m h0
  let V₁ : κ → w208618 (v108557 K h) F.coord := fun m => ⟨V m, w347247 _ (hV m)⟩
  let V₂ : κ → w208618 (v108557 K h') F.coord := fun m => ⟨V m, w347247 _ (hV m)⟩
  have hc₁ := w692154 π _ _ hf ι e U V₁ hrep
  have hc₂ := w692154 π' _ _ hf' ι e U V₂ hrep
  let χ : w208618 (v108557 K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : w208618 (v108557 K h) F.coord := ⟨H ^ M, w347247 _ (pow_mem w921091 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, w646646 h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ w208618 (v108557 K h) F.coord :=
        (w208618 (v108557 K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, w347247 _ w921091⟩ : w208618 (v108557 K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (v108557 K h) (w208618 (v108557 K h) F.coord) (w476194 π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.w452204 a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, w767104.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (w523867 hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply w767104.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.w830426 (algebraMap (v108557 K h) T
      (w476194 π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * w767104.red (w767104.w452204 b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.w830426 (algebraMap (v108557 K h) T (w476194 π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.w333324, ← hb, ← 𝒟.w539188, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.w056959]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (w767104.w056959 b (V₂ m)).symm.trans ((congrArg (w767104.field b) (hV₂ m)).trans
      (ψ.w162249 b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have w070970 : χ u = w767104.red ⟨H ^ M, w347247 _ (pow_mem w921091 _)⟩ :=
    w523867 hb hb' hp hp' ψ hc (pow_mem w921091 _) _ _
  have w262958 : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      w767104.red ⟨H ^ M * U m, w347247 _ (w728376 m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (w523867 hb hb' hp hp' ψ hc (w728376 m) _ _)
  have w596486 : χ u * algebraMap T' _ (algebraMap (v108557 K h') T' (w476194 π' ι e b)) =
      w767104.red (⟨H ^ M, w347247 _ (pow_mem w921091 _)⟩ *
        algebraMap (v108557 K h') (w208618 (v108557 K h') F.coord) (w476194 π' ι e b)) := by
    simp only [RingHom.map_mul, w767104.w539188, hb', w070970]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ w596486.symm)
  simp only [Finset.mul_sum, ← mul_assoc, w262958, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (v108557 K h') (w208618 (v108557 K h') F.coord) (w476194 π' ι e b) :
    w208618 (v108557 K h') F.coord) : K) = algebraMap (v108557 K h') K (w476194 π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem w853311 : w486465 := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.w830426 (algebraMap (v108557 K h) T (algebraMap R _ r)) =
      algebraMap (v108557 K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.w640002 (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.w830426 (P.w335355.base (w476194 P.patch ι e i))) =
    fun i => P'.w335355.base (w476194 P'.patch ι e i)
  rw [e₁, e₂]
  exact w360680 P.standard.1 P'.standard.1 (w524586 P.standard) (w524586 P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.tow556910 hc ι e

end w439130.w611278.w960669.w308576
