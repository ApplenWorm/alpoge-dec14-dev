import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w601605

def w328027 {d : ℕ} (X : w931289 d) : w198150 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (w951798 _ Unit g g' H H).1 h hb, he⟩

theorem w804391 {d : ℕ} (X : w931289 d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem w590140 {d N : ℕ} (X : w931289 d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.w889322 s e) :
    X.w889322 s' e :=
  ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

theorem w713358 {d : ℕ} (X : w931289 d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem v245173 {d : ℕ} (X : w931289 d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end w601605

theorem w601605 : w269050 := by
  intro w732912 hPow G G' hGG' w080602 w875129 w018676 g d X hX
  have hG : w767388 G := hGG'.1
  obtain ⟨-, w890316, -, -, w362630, -⟩ := w080602
  have hn : X.n ≤ d + 2 := w601605.w804391 X
  have w375690 : d + 2 ≤ g := hX.1
  obtain ⟨w271445, hj0⟩ : ∃ w271445, w271445 = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = w271445 + X.n + 4 := ⟨_, rfl⟩
  have w159131 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨w085608, w029106, w568571⟩ := w732912 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (w601605.v245173 X) (w271445 + 1)
  have w365541 : ∀ a, X.w232148 m0 (X.y a ^ (w271445 + 1) * w085608) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := w568571 O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : w271445 + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have w376340 : X.w232148 m0 w085608 := by simpa [X.one] using w365541 1
  obtain ⟨N, e, w826622, w477261⟩ := w875129 m0 d m0 X (w601605.w590140 X w159131 hX) le_rfl
  have w022853 : w085608 ∈ v814383 e := w477261 _ w376340
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have w083982 : m0 ≤ t := ht ▸ (hG.v269580 m0).le
  have w744165 : N ≤ t := ht ▸ w826622.1
  have w349346 : (w601605.w328027 X).w889322 t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => w601605.w968506 (by omega) (hX.2 l)⟩
  have hq : ∀ i, w913216 (G t) X.y (e i) := fun i =>
    w362630 (w601605.w328027 X) t (Fin (d + 2)) X.y (e i) w349346 (ht ▸ w826622.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb w055743 hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, w963605⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, w755456, hC, -, -, hmul, w462571, -, w994600, -, -, w217862, -⟩ :=
    w951798 (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : v992012 P Δ := by
    have := ((w951798 (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [w963605, hP] using this
  have w779334 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have w977297 : aeval X.y Δ ≠ 0 := by
    rw [w963605, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => w055743 i
  have w541608 : ∀ x ∈ v814383 e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [w963605, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => w601605.w713358 X _)
        (w601605.w713358 X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, w344415⟩ : ∃ s2, s2 = L + m0 + (w271445 + 1) + t := ⟨_, rfl⟩
  obtain ⟨w128421, w133208, w992106, w250487, w718079⟩ :=
    w018676 s2 d L m0 (w271445 + 1) N X e (w601605.w590140 X (by omega) hX)
      (w601605.w590140 X (by omega) (ht ▸ w826622)) (by omega) (by omega) w085608 w022853 w029106 w365541
  have hres := hPow d L m0 w271445 X w128421 Δ w718079 w779334 (w541608 w128421 w133208)
  obtain ⟨w624511, w874173⟩ : ∃ w624511, w624511 = G s2 + 2 * L := ⟨_, rfl⟩
  have w346424 : s2 < G s2 := hG.v269580 s2
  have hsize : w854558 (G w624511) X.τ (w128421 ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim w128421 X.y
    have hw : ∀ l, w854558 w624511 (w601605.w328027 X).y (w l) := by
      intro l
      cases l with
      | none => exact w601605.w968506 (by omega) w250487
      | some i => exact w601605.w968506 (by omega) (hX.2 i)
    have hquot : w913216 w624511 w (w128421 ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have w430777 := w951798 (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := w430777.2.2.2.2.2.2.2.1 (w430777.2.2.1 none) L
        have h2 := (w951798 (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (w951798 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (w951798 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) w624511 _ 0).1
          (by omega) h3
      · have := (w951798 (Option (Fin (d + 2))) (Fin (d + 2)) w624511 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (w890316 (w601605.w328027 X) w624511 (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.w016201 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have w009678 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.v707039 hn2 w009678
  have w826426 : w271445 ≤ G^[4] g := hj0 ▸ hG.v904578 (hG.up h2g (by norm_num)) hn3
  have w390114 : m0 ≤ G^[5] g := by
    have : w271445 + (X.n + 4) ≤ G^[5] g := hG.v707039 w826426 (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have w046116 : t ≤ G^[6] g := ht ▸ hG.v073861 w390114
  have w103939 : G t ≤ G^[7] g := hG.v073861 w046116
  have w331214 : P ≤ G^[8] g := hP ▸ hG.v904578 (hG.up (w744165.trans w046116) (by norm_num)) w103939
  have w139572 : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.w397981 g) (by norm_num))
  have w847376 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.v707039 w331214 w139572
    omega
  have w088121 : s2 ≤ G^[12] g := by
    have w754179 := hG.v707039 w847376 (hG.up w390114 (by norm_num))
    have w206190 := hG.v707039 w754179 (hG.up (show w271445 + 1 ≤ G^[10] g by
      have : w271445 + 2 ≤ G^[10] g :=
        hG.v707039 (hG.up w826426 (show 4 ≤ 9 by norm_num)) (hG.up w139572 (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.v707039 w206190 (hG.up w046116 (by norm_num))
    rw [w344415]; exact h12
  have w523035 : w624511 ≤ G^[14] g := by
    have h13 := hG.v073861 w088121
    have w754179 := hG.v904578 (hG.up w139572 (by norm_num)) w847376
    have := hG.v707039 h13 (hG.up w754179 (by norm_num))
    rw [w874173]; exact this
  have w635168 : G w624511 ≤ G' g := hGG'.le (hG.v073861 w523035) (by norm_num)
  have w242643 : m0 * L + w271445 * L ≤ G' g := by
    have h1 := hG.v904578 (hG.up w390114 (by norm_num)) w847376
    have h2 := hG.v904578 (hG.up w826426 (by norm_num)) w847376
    exact hGG'.le (hG.v707039 h1 h2) (by norm_num)
  refine ⟨m0 * L, w271445 * L, w128421 ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), w242643, ?_,
    mul_ne_zero (pow_ne_zero _ w992106) w977297, w601605.w968506 w635168 hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end w439130.w705092.w374723
