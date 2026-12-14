import P.M99682
import P.M55660
import P.M41047

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem w047387 (hM : w001898 g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold w493923; ring) : 4 ∣ w493923 g).mul_right _).trans hM

private theorem w425938 (i : K →+* ℂ) (θ : (Fin g → ℂ) → w935068 g M → ℂ)
    (G : MvPolynomial (w935068 g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem w644528 (i : K →+* ℂ) (G : MvPolynomial (w935068 g M) K) :
    G ∈ w798904 K i Ω M ↔ ∀ z, eval₂ i (w304546 M Ω z) G = 0 :=
  w425938 i _ G

private theorem w241167 (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : w421579 Ω) {i : K →+* ℂ}
    {y : w935068 g M → K} (hy : w046480 i (w667951 M Ω) y) :
    v760179 i y (w667951 M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine w421579.w937067 h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : w855666 b * w385834 Ω (v749107 b) = 0 :=
    (w360781 h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : w385834 Ω (v749107 b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [w242173.K.v821038, v159054, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem w851363 (z : w644027 g M K) (M₀ : M ≠ 0) :
    ∃ y : w935068 g M → K, v760179 z.i y (w667951 M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, w568087, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = w855666 b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← w368857, w855666]
    congr 1
    simp only [dotProduct, w040329, v749107]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : w385834 z.Ω (v749107 b) = κ * z.i (z.y b) := congrFun hκ b
  rw [w360781 z.w499241.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem w735058 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem w927825 (hg : g ≠ 0) (M₀ : M ≠ 0) (h : w421579 Ω) (i : K →+* ℂ)
    (σ : w935068 g M → w935068 g M) (ε : w935068 g M → ℂ)
    (G : MvPolynomial (w935068 g M) K) :
    (∀ z, eval₂ i (fun c => ε c * w304546 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * w304546 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, w735058]
    exact w420881 hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem w193842 [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : w001898 g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : w421579 Ω) (h' : w421579 Ω')
    {y : w935068 g M → K} (hy : v760179 i y (w667951 M Ω))
    (hy' : v760179 s y (w600508 M n Ω' 0)) (G : MvPolynomial (w935068 g M) K) :
    (∀ z, eval₂ i (w304546 M Ω z) G = 0) ↔ ∀ z, eval₂ s (w600508 M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (w304546 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (w392209 W z)]
    have twist (z) : w600508 M n Ω' z = w304546 M Ω' z :=
      (funext fun c => congrArg (w264123 M Ω' z) (Subsingleton.elim _ _)).trans (w398666 h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := w755088 (g := g) M₀ (w047387 hM) hn
    have e (z) : w600508 M n Ω' z = fun c => ε c * w304546 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := w927825 hg M₀ h i id 1 G
    have right := w927825 hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      w623027 M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem w263512 [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : w001898 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : w421579 Ω) {y : w935068 g M → K}
    (hy : v760179 i y (w667951 M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (w935068 g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (w304546 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (w798904 K i Ω M) := by
  obtain ⟨m, hm⟩ := w634759
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (w047387 hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := w851363 z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := w959208 M₀ (w047387 hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← w368857, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [w398666 h]; exact hw)).2
  simp only [w398666 h] at points
  have comap : w798904 K (z.i.comp (algebraMap K F)) z.Ω M =
      (w798904 ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, w644528, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (w637605 z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, w018069⟩, rfl⟩
  rw [comap]
  refine w427011 z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, w018069, map_zero]
  have conjugate := (w623027 (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [w398666 h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [w644528, eval₂_id, eval_map, w398666 h] using conjugate

private theorem w398829 [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : w001898 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : w421579 Ω) {y : w935068 g M → K}
    (hy : v760179 i y (w667951 M Ω)) :
    Ideal.map (map i) (w798904 K i Ω M) = w798904 ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, w644528, eval₂_id, eval_map] using hP
  rw [w644528] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (w935068 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (w798904 K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (w798904 K i Ω M) :=
          Ideal.mem_map_of_mem _ ((w644528 _ _).2 fun z => by simp [w392209])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (w392209 Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := w927825 hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact w263512 M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem w872784 (M₀ : M ≠ 0) (hM : w001898 g ∣ M) : w031002 g M := by
  intro τ h L _ _ i y hy root
  have hy' := w241167 M₀ (w047387 hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := w338128 M₀ i i root
    exact w398829 M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := w338128 M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := w266821
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (w047387 hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := w755088 (g := g) M₀ (w047387 hM) hn
  have e (z) : w600508 M n W z = fun c => ε c * w304546 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, w568087, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [w644528, w193842 M₀ hM hn hi hs h hW hy' ⟨κ, w568087, hκ⟩]
  simp only [e]
  exact (w425938 s (fun z c => ε c * w304546 M W z (σ c)) G).symm

end w595962
