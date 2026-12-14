import P.M80105
import P.M12611
import P.M95504

set_option autoImplicit false
noncomputable section
namespace w399838.F.w915899
open Matrix Complex Filter Topology Metric MvPolynomial w581521 w581521.N w581521.N.w019269
open w810138 (w478944)
open w810138.v028199 (w745872 w239087)
open w581521.N.w082629 (w657071 v749107 v152324 w947202 v949032)
open w581521.N.w593959 (v674267 v579514)
variable {D : w063846} {α κ κ' : Type}

theorem w581994 (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def w764599 {n : ℕ} : w427199 n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def w184513 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem w261230 {u v G G' : w427199 D.n ℂ} (a : v298013 D G) (a' : v298013 D G') (e : G' = u * G) (c : u * v = v * u) :
    v674267 G' * v * G' = v674267 G * v * G := by
  refine w700275 a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, v579514 a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, v579514 a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem w736778 {x : w295602 D.n ℂ} (h : w098575 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [w581521.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem w382262 {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] w295602 D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : w422311 Z ∧ w422311 A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : w427199 D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, w422311 A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, w277002, hb⟩ := w082629.w246440 (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have w844658 : ‖(fun i j => (v i j : ℂ) : w523590 D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : w427199 D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : w523590 D.n)‖ := fun w => hb w _
  have w486047 : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨w184513 (w764599 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ w747705.w447472 D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w w850106 w392929 w705478 => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (w736778 (z.1 ζ u) i e) (w486047 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (w486047 i e) (w736778 (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left w392929 w277002) w844658 (norm_nonneg _) p2)
      rw [w747705.w512220, add_mul, mul_add, w850106.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (w705478 k).trans (by nlinarith)
def w854751 (θ : w295602 D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (w295602 D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, w478944 x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : w239087) (w109143 : w781405) (w059429 : N.w943397)
include h0 w109143 w059429
theorem w361913 [Fintype α] {θ : w295602 D.n ℝ → α → ℂ} {𝔊} (h : v821721 θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    w830823 ε (fun V : w854751 θ m δ => w947202 V.1) (fun V => v949032 V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have w374330 : ∀ {ζ y} d, w165337 D (G ζ) x₀ y → (D.w746031 d y ↔ D.w746031 (v674267 (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((w109143 _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (v579514 (h.aut ζ))]
  have p1 := h.pm _ (w657071 ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => w710725 (Sum.inr j)
  have w042049 : w508730 (w657071 ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => v152324 fun e => x (.inl e) := fun i j => w710725 (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := w295311 h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.w464246
    (w287700 := fun d ζ => D.w746031 (v674267 (G ζ) * v152324 d * G ζ) x₀) (w716311 (((w032408 p1).mul w042049).mul p1) x₀) hε
  obtain ⟨x₂, w838305⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, w862646⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', w905775, w590779⟩ := w382262 h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => v749107 (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', w947202 V Y (v749107 (G ζ) x₀) (v (v749107 (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) w905775
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, w911673, h7⟩ := hC (c' * Y) S' (fun ζ e => v (v749107 (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (w374330 _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := w590779 Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [w747705.w128633]; exact Commute.zero_right _) ((w838305 j).trans (c0 2))
        fun k => (w862646 (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.w746031 · x₀) (w261230 (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, w747348, w583709, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (w583709.trans (c0 1)) fun k => (w747348 k).trans (c0 1)
      rw [w747705.w758509]
      exact Commute.smul_right (w082629.v888293 w109143 (t p m).1 ((w374330 _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨w747348, w583709⟩ := w082629.w754461 w109143 h.mem w059429 (g := fun s => G (ζ s)) (h.pm _ _ _ (w402188.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := w082629.w808087 (w747348.eventually_analyticAt.and (h1.eventually_analyticAt.and (w583709.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (w911673.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => v749107 (G (ζ (ρ * t))) x₀, fun t => v152324 (d (ρ * t)), ⟨w082629.w499379 fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    w082629.w499379 (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (w374330 _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show v749107 (G (ζ (ρ * t))) x₀ = v749107 (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change v152324 (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem w301960 (sl : w252701) (w236842 : w912355) (w894435 : w268837) (sg : w149537) : w279450 := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 w731638 w969539 using w885558 w109143 w059429 hM sl w236842 w894435 h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using w581994 κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => w830823.v738330 (fun i : Σ a : 𝒞, n a => w361913 h0 w109143 w059429 (w731638 _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (w903369 := {q | D.v035323 P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := w969539 a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, w082629.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end w399838.F.w915899
