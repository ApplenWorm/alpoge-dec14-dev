import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w835317

def w328027 {n : ℕ} (X : w523590 n) : w198150 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (w951798 _ Unit g g' H H).1 h hb, he⟩

theorem w590140 {n r : ℕ} (X : w523590 n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.w889322 s e) :
    X.w889322 s' e :=
  ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

theorem w462990 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : w678714 s τ) : w678714 s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => w968506 h (hw l), hg⟩

theorem w666759 {n : ℕ} (P : v894449 n) {s s' : ℕ} (h : s ≤ s') (hP : P.v074912 s) : P.v074912 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨w462990 h h1, w590140 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, w915672⟩ := h4 C hC
  exact ⟨w462990 h c1, w590140 _ h c2, w968506 h w915672⟩

theorem v259204 {n : ℕ} {X Y : w523590 n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem w765690 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem w693818 {n N : ℕ} (X : w523590 n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.w071360 O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.w071360 O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end w835317

theorem w835317 : w947287 := by
  intro w419093 hPow G G' hGG' w080602 w773021 w962639 w590955 s n P f hPs hf w050337
  have hG : w767388 G := hGG'.1
  obtain ⟨w571516, w890316, -⟩ := w080602
  have hf1 : P.w869807 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using w050337 i
  obtain ⟨N, e, w826622, w477261⟩ := w962639 s n P hPs
  have w090064 : f ∈ v814383 e := w477261 f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have w026638 : s ≤ s1 := by
    have := hG.w016201 2 s
    simpa [hs1] using this
  have w310077 : G s ≤ s1 := by rw [hs1]; exact (hG.v269580 (G s)).le
  obtain ⟨H, w152520, w954584, -, hHp⟩ := w773021 s1 n (hns.trans w026638)
  have w406710 : ∀ C ∈ P.log, w854558 s1 C.Y.τ 1 ∧ ∀ j, w854558 s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : w854558 s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have w428092 := ((w419093 n C.Y).1 P.B C.ι C.map).2.2.1
    have w284325 : ∀ j, w854558 (G s) C.Y.τ (C.ι (e j)) := fun j => (w428092 (G s) (e j)).mpr (w826622.2 j)
    have ha' : w854558 (G s) C.Y.τ C.a := w835317.w968506 (hG.v269580 s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (w571516 (w835317.w328027 C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := w835317.w968506 w310077 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (w571516 (w835317.w328027 C.Y) (G s) C.a (C.ι (e j)) ha' (w284325 j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have w647932 : Δ ≠ 0 := hΔ ▸ w835317.w765690 P.B.basis.1 w152520
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have w216390 : ∀ b ∈ v814383 e, ∀ C ∈ P.log, ∀ O, w032380 O C.t →
      C.Y.w071360 O (G s1) (C.ι Δ) ∧ C.Y.w071360 O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have w051962 : C.ι Δ = aeval C.Y.τ H := hΔ ▸ w835317.v259204 C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (w406710 C hC).1
      simpa [w051962] using this
    · have hz : ∀ j, C.Y.w071360 O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((w406710 C hC).2 j)
      have w745081 : ∀ x ∈ v814383 e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := w835317.w693818 C.Y O hO.1 (G s1) _ hz _ (w745081 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, w051962]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, w344415⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, w847326, w055743, w292343, w802105⟩ :=
    w590955 s2 n L N P e (w835317.w666759 P (by have := (hG.v269580 s).le; omega) hPs)
      (w835317.w590140 _ (by omega) w826622) (by omega) f w090064 hf w050337
  have hres : P.w869807 L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ w802105) (w216390 b w847326)
    rw [hL]
    exact this
  obtain ⟨w624511, w874173⟩ : ∃ w624511, w624511 = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : w854558 (G w624511) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : w854558 s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, w854558 (G s) P.B.τ (P.B.τ l) :=
      (w571516 (w835317.w328027 P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have w949521 : G s ≤ s2 := by omega
    have w216656 : G s2 ≤ w624511 := by omega
    have w758540 : s2 ≤ G s2 := (hG.v269580 s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, w854558 w624511 (w835317.w328027 P.B).y (w l) := by
      intro l
      cases l with
      | none => exact w835317.w968506 w216656 w292343
      | some i => exact w835317.w968506 (by omega) (hτ i)
    have hquot : w913216 w624511 w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have w430777 := w951798 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := w430777.2.2.2.2.2.2.2.1 (w430777.2.2.1 none) L
        have h2 := (w951798 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 w954584 some
        have h3 := (w951798 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (w951798 (Option (Fin n)) (Fin n) (L * 1 + G s1) w624511 _ 0).1 (by omega) h3
      · have := (w951798 (Option (Fin n)) (Fin n) w624511 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (w890316 (w835317.w328027 P.B) w624511 (Option (Fin n))).1 w _ hw hquot
  have w417284 : G s ≤ G^[1] s := by simp
  have w497691 : s1 ≤ G^[2] s := hs1 ▸ hG.v073861 w417284
  have w199154 : G s1 ≤ G^[3] s := hG.v073861 w497691
  have hn3 : n ≤ G^[3] s := hns.trans (hG.w016201 3 s)
  have w078760 : P.m ≤ G^[3] s := hms.trans (hG.w016201 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.w397981 s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.v904578 h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.v904578 h4 (hG.up w078760 (by norm_num))
  have w911673 : G s1 + 2 * n * P.m ≤ G^[6] s := hG.v707039 (hG.up w199154 (by norm_num)) h5
  have w313712 : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have w566668 : L ≤ G^[7] s := hL ▸ hG.v707039 w911673 w313712
  have w088121 : s2 ≤ G^[8] s := w344415 ▸ hG.v707039 w566668 (hG.up w417284 (by norm_num))
  have w030915 : G s2 ≤ G^[9] s := hG.v073861 w088121
  have w754179 : G s2 + L ≤ G^[10] s := hG.v707039 w030915 (hG.up w566668 (by norm_num))
  have w523035 : w624511 ≤ G^[11] s := w874173 ▸ hG.v707039 w754179 (hG.up w199154 (by norm_num))
  have w635168 : G w624511 ≤ G' s := hGG'.le (hG.v073861 w523035) (by norm_num)
  have w406982 : L ≤ G' s := hGG'.le w566668 (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, w406982, mul_ne_zero (pow_ne_zero _ w055743) w647932,
    w835317.w968506 w635168 hsize, hres⟩

end w439130.w705092.Cone
