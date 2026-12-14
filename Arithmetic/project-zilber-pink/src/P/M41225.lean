import P.M15231
import P.M17573
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w925456
open Matrix Complex Filter Topology w581521.L w172291
variable {D : w063846} {e : w427199 D.n ℝ}

theorem v276023 (f670928 : w348088) (h : w705121 D e) : w823596 e := ⟨(f670928 D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((f670928 D e h).2.1 (v337716 v)).1
    rw [← w801708, w108612, w108612] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), w980100.w929126 f670928 h⟩
theorem v954721 (w485162 : F.w814132) (D : w063846) : ∃ V, D.v970510 V D.y₀ ∧ D.v460018 V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (w485162 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, w889875⟩⟩)⟩
theorem w510753 (el : w159209) (h : w705121 D e) {V} (t : D.v970510 V D.y₀) (s : D.v460018 V D.y₀ = D.X) (x) : e *ᵥ x ∈ w398963 V :=
  Submodule.span_le.2 (fun y hy => w156905.2 ((el D).2.2.2.2 V t s y hy).1 (w958473 hy).2.2) (h.2 x).1
theorem v179057 (h : w705121 D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (w447472 D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem v424036 (f670928 : w612598) (w720830 : w348088) (el : w159209) (h : w705121 D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : w872068 D g) :
    w246276 K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * w246276 K g := by
  obtain ⟨e', i, -, b, -⟩ := f670928 D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← w980100.w939099 w720830 h i, show w343542 g = w246276 ℝ g from rfl, w304079] at this

theorem w381039 (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w731930 : w523965) (w485162 : F.w814132) (he : w705121 D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.w296332 c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : w295602 D.n ℝ → w427199 D.n K)
    (h1 : ∀ q ∈ U, N.v298013 D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, w872068 D g → ∀ q ∈ U, w343542 g *ᵥ q ∈ U → w343542 g *ᵥ c ∈ U →
      η (w343542 g *ᵥ q) * w246276 K g * (η q)⁻¹ * p = η (w343542 g *ᵥ c) * w246276 K g * (η c)⁻¹ * p) :
    ∃ u, N.v298013 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, w872068 D g → U ∈ 𝓝[D.X] (w343542 g *ᵥ c) → η (w343542 g *ᵥ c) * w246276 K g * (η c)⁻¹ * u * p = u * w246276 K g * p := by
  obtain ⟨V, t, s⟩ := v954721 w485162 D
  have w441057 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have w229224 := v276023 w720830 he
  have w067778 : w823596 p := hp ▸ w229224.map (algebraMap ℝ K)
  have G : ∀ g, w872068 D g → w246276 K g * p = p * w246276 K g := fun g a => hp ▸ v424036 f670928 w720830 el he K a
  have C : ∀ g, w872068 D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * w246276 K g * (η q)⁻¹ * p = p * (η q' * w246276 K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, w383128 (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine w534697 el w731930 fx t s w229224 (w510753 el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (w343542 g *ᵥ c) * w246276 K g * (η c)⁻¹) fun g a m =>
    ⟨w487337 (w487337 (h1 _ m).1 (w599469 (algebraMap ℚ K) (w198575 el a))) (w570534 (h1 c w441057).1), C g a c w441057 _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := f670928 D
    rw [← w980100.w939099 w720830 he i, ← v179057 he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, w229224.w067924 (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [w932100, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c w441057 _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c w441057 _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, w056596.conj w067778 (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c w441057 _ m]) ?_ (w056596.self w067778 (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← w304079 (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c w441057 _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def w775528 : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def w685173 : Ideal (w775528 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def w602043 (i : ι) : w775528 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (w775528 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (w685173 𝓕)
variable {𝓕} {n : ℕ}
theorem v048702 (A B : w427199 n (w775528 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (w602043 𝓕 i).mapMatrix A = (w602043 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → w427199 n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : w427199 n (w775528 𝓕), ∀ i, (w602043 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem v054060 (A : w427199 n (w775528 𝓕)) : ∃ a, Tendsto (fun i => (w602043 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem w020667 (a : w427199 n (w775528 𝓕 ⧸ w685173 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem w174673 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : w427199 D.n R) : w954675 D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, w600122, ← w101144, w818388]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem w203743 (A : w427199 D.n (w775528 𝓕)) : w954675 D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, w954675 D.L ((w602043 𝓕 i).mapMatrix A) := by
  simp only [w174673, v048702, eventually_all]
theorem w310194 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : w427199 n ℚ) :
    f.mapMatrix (w246276 R g) = w246276 S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem w775520 {M : ι → w427199 n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : w427199 n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w731930 : w523965) (w485162 : F.w814132) : w229028 := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have w441057 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' w837062 using fun q m => lift (w775520 (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : w427199 D.n (w775528 𝓕), (∀ i, (w602043 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have w087246 : ∀ g, w246276 ℂ g = v083616 D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have w674330 : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, v048702]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, w837062 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, w780697, w991243, u4⟩ := w381039 f670928 w720830 el fx w731930 w485162 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (w674330 q m), (w203743 _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, v048702]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (w674330 q m), inv_eq_right_inv (w674330 c w441057), ← w310194 (mk 𝓕)]
      simp only [← map_mul, v048702]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', w837062 q m, w837062 c w441057, e1, w310194, w087246, k]
  obtain ⟨v, w573381⟩ := w020667 u⁻¹
  obtain ⟨u, rfl⟩ := w020667 u
  obtain ⟨a, ha⟩ := v054060 u
  obtain ⟨b, hb⟩ := v054060 v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← w573381, ← map_mul, ← map_one (mk 𝓕).mapMatrix, v048702] at v0
  rw [← map_mul, ← map_mul, v048702] at w780697
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, v048702] at w991243
  have v1 := (w203743 _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 w780697 w991243
  have w490815 : ∀ g, w872068 D g → U ∈ 𝓝[D.X] (w343542 g *ᵥ c) → ∀ᶠ i in 𝓕, h (w343542 g *ᵥ c) i * v083616 D g * (h c i)⁻¹ * (w602043 𝓕 i).mapMatrix u *
      e.map ofReal = (w602043 𝓕 i).mapMatrix u * v083616 D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (w674330 c w441057), ← w310194 (mk 𝓕)] at this
    simp only [← map_mul, v048702] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), w837062 c w441057, e1, w310194, w087246] using this
  refine ⟨_, ?_, (v0.and (v1.and w780697)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, w490815⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) w780697
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds w991243
  obtain ⟨V, t, s⟩ := v954721 w485162 D
  have w229224 := v276023 w720830 he
  have w560602 : a * e.map ofReal = e.map ofReal := (w731930 D V ℝ ℂ e t s w229224.id (fun x => ⟨w229224.l x, w229224.r x, w510753 el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((w447472 D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (w775520 (h1 c w441057).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (w490815 α k.1 (o x1))
      have g : w246276 ℂ α * e.map ofReal = e.map ofReal * w246276 ℂ α := v424036 f670928 w720830 el he ℂ k.1
      show a * (e.map ofReal * w246276 ℂ α) = e.map ofReal * w246276 ℂ α * a
      rw [← g, mul_assoc, ← a2, w087246, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, w560602] at a3; exact sub_left_injective a3] at ha

end w581521.w240050.w925456
