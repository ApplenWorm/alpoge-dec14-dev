module
public import P.M04434
public import P.M85668

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open MvPolynomial Filter Topology

namespace w597018

variable [Algebra w687479 ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra w687479 E] {x : w935068 g M → E} {J : Type} {z : J → Fin g → ℂ}

def w650267 (hM : 0 < M) (D : ℕ) (P : MvPolynomial (w935068 g M) w687479) :
    MvPolynomial (w935068 g M) w687479 :=
  w850881 (fun _ => ()) (fun _ : Unit => w450659 hM) (fun _ => D) P

theorem w712433 {K : Type} [Field K] [Algebra w687479 K] (D : ℕ) (P : MvPolynomial (w935068 g M) w687479)
    (hD : P.totalDegree ≤ D) :
    (∀ y : w935068 g M → K, y (w450659 hM) ≠ 0 → aeval y (w650267 hM D P) =
      y (w450659 hM) ^ D * aeval (fun c => y c / y (w450659 hM)) P) ∧
    (w650267 hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := w164912 (w935068 g M) Unit w687479 K (fun _ => ())
    (fun _ => w450659 hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (w148587 _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem w316870 (hx : w174664 τ hM x) (hz : w598842 M τ z)
    (h0 : ∀ j, w304546 M τ (z j) (w450659 hM) ≠ 0) (j : J)
    (P : MvPolynomial (w935068 g M) w687479) :
    aeval x P = 0 ↔ aeval (w944897 hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := w712433 (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := w712433 (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (w650267 hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [w530351, hx1] at hrel
  have w004750 := hC (fun c => w304546 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [w004750] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (w650267 hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, w011707] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, w011707]
      rw [w004750]
      exact mul_eq_zero_of_right _ h

theorem w065115 (hx : w174664 τ hM x) (hz : w598842 M τ z)
    (h0 : ∀ j, w304546 M τ (z j) (w450659 hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[w687479] ℂ, ∀ P : MvPolynomial (w935068 g M) w687479, ev (aeval x P) = aeval (w944897 hM τ (z j)) P :=
  w118930 x hx.1 _ (w316870 hx hz h0 j)

theorem w901264 (hx : w174664 τ hM x) {w : Fin g → ℂ}
    (hw : w304546 M τ w (w450659 hM) ≠ 0) {ev : E →ₐ[w687479] ℂ}
    (w000881 : ∀ P : MvPolynomial (w935068 g M) w687479, ev (aeval x P) = aeval (w944897 hM τ w) P) : w078688 τ x w ev := by
  unfold w078688 w046480
  refine ⟨w304546 M τ w (w450659 hM), funext fun c => ?_⟩
  have := w000881 (X c)
  rw [aeval_X, aeval_X] at this
  show _ = w304546 M τ w (w450659 hM) * ev (x c)
  rw [this, w944897]
  field_simp

theorem w367332 (hx : w174664 τ hM x) (hτ : w208862 τ)
    (w713276 : ∀ w, w304546 M τ w ≠ 0) (w692779 : DenseRange (w443008 τ))
    (hd : ∀ c : w935068 g M, Differentiable ℂ fun w => w304546 M τ w c)
    [Fintype J] [DecidableEq J] (hz : w598842 M τ z)
    (h0 : ∀ j, w304546 M τ (z j) (w450659 hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × w935068 g M // p.1 ≠ j} w687479)
    (P : Fin n → MvPolynomial (w935068 g M) w687479) (hP : LinearIndependent w687479 fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w944897 hM τ (z p.1.1) p.1.2) (A i) *
      aeval (w944897 hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w944897 hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := w450659 (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let w745446 : {p : J × w935068 g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let w657810 : {b : J // b ≠ j} → {p : J × w935068 g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let w284578 : Fin n → MvPolynomial (w935068 g M) w687479 := fun k => w650267 hM D (P k)
  let w921982 : Fin n → MvPolynomial {p : J × w935068 g M // p.1 ≠ j} w687479 :=
    fun k => w850881 w745446 w657810 (fun _ => D') (A k)
  have w758293 : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, w030420 w745446 b m ≤ D' := fun k m hm b =>
    (w148587 w745446 b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => w164912 _ _ w687479 ℂ w745446 w657810 (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have w279884 : ∀ k, aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (z p.1.1) p.1.2) (w921982 k) =
      (∏ b : {b : J // b ≠ j}, w304546 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w944897 hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have w403388 : ∀ k (w : Fin g → ℂ), w304546 M τ w c0 ≠ 0 →
      aeval (fun c => w304546 M τ w c) (w284578 k) = w304546 M τ w c0 ^ D * aeval (w944897 hM τ w) (P k) :=
    fun k w hw => (w712433 (K := ℂ) D (P k) (w758293 k)).1 _ hw
  have hPx : ∀ k, aeval x (w284578 k) = aeval x (P k) := fun k => by
    rw [(w712433 (K := E) D (P k) (w758293 k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have w942914 : ∀ k, (w284578 k).IsHomogeneous D := fun k => (w712433 (K := ℂ) D (P k) (w758293 k)).2
  let G : MvPolynomial (J × w935068 g M) w687479 :=
    ∑ k, rename Subtype.val (w921982 k) * rename (fun c => (j, c)) (w284578 k)
  have w089497 : ∀ w : J → Fin g → ℂ, aeval (w011707 M τ w) G = ∑ k,
      aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (w p.1.1) p.1.2) (w921982 k) *
        aeval (fun c => w304546 M τ (w j) c) (w284578 k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (w011707 M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [w089497]
    have : ∀ k, aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (z p.1.1) p.1.2) (w921982 k) *
        aeval (fun c => w304546 M τ (z j) c) (w284578 k) =
        ((∏ b : {b : J // b ≠ j}, w304546 M τ (z b.1) c0 ^ D') * w304546 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w944897 hM τ (z p.1.1) p.1.2) (A k) *
            aeval (w944897 hM τ (z j)) (P k)) := fun k => by
      rw [w279884 k, w403388 k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have w796801 : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (w443008 τ (q (w745446 p))) p.1.2) (w921982 k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [w046480] at hq
    choose y κ w041011 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => w713276 (w443008 τ (q b)) (by rw [w041011 b, hb, zero_smul])
    let α : Fin n → w687479 := fun k => aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => y (w745446 p) p.1.2) (w921982 k)
    have w269974 : ∀ k, aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} =>
        w304546 M τ (w443008 τ (q (w745446 p))) p.1.2) (w921982 k) = (∏ b, κ b ^ D') * algebraMap w687479 ℂ (α k) := fun k => by
      have e : (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (w443008 τ (q (w745446 p))) p.1.2) =
          fun p => κ (w745446 p) * (algebraMap w687479 ℂ ∘ fun p => y (w745446 p) p.1.2) p := by
        funext p
        rw [w041011]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap w687479 ℂ ∘ fun p => y (w745446 p) p.1.2), aeval_algebraMap_apply]
    have w022392 : ∀ w579066 : Fin g → ℂ,
        ∑ k, algebraMap w687479 ℂ (α k) * aeval (fun c => w304546 M τ w579066 c) (w284578 k) = 0 := by
      intro w579066
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then w579066 else w443008 τ (q ⟨b', h⟩)
      have := hG w
      rw [w089497] at this
      have w784294 : (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (w p.1.1) p.1.2) =
          fun p => w304546 M τ (w443008 τ (q (w745446 p))) p.1.2 := funext fun p => by
        show w304546 M τ (w p.1.1) p.1.2 = w304546 M τ (w443008 τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = w443008 τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = w579066 := by simp [w]
      simp only [w784294, w269974, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (w935068 g M) w687479 := ∑ k, α k • w284578 k
    have w431276 : Q ∈ w798904 w687479 (algebraMap w687479 ℂ) τ M := (w530351 Q).2 fun w579066 => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact w022392 w579066
    have w640500 : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (w942914 k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D w640500).2 w431276
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [w269974 k, hα k, map_zero, mul_zero]
  have w264725 : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (v (w745446 p)) p.1.2) (w921982 k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × w935068 g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => w304546 M τ (v (w745446 p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (w745446 p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (v (w745446 p)) p.1.2) (w921982 k) :=
      (v845200 (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => w304546 M τ (v (w745446 p)) p.1.2) hp (w921982 k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => w443008 τ (q b) :=
      DenseRange.piMap fun _ => w692779
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => w796801 q k)) v
  have := (w264725 i fun b => z b.1 :
    aeval (fun p : {p : J × w935068 g M // p.1 ≠ j} => w304546 M τ (z p.1.1) p.1.2) (w921982 i) = 0)
  rw [w279884 i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem v457027 (hx : w174664 τ hM x) (hτ : w208862 τ)
    (w713276 : ∀ w, w304546 M τ w ≠ 0) (w692779 : DenseRange (w443008 τ))
    (hd : ∀ c : w935068 g M, Differentiable ℂ fun w => w304546 M τ w c)
    [Fintype J] [DecidableEq J] (hz : w598842 M τ z)
    (h0 : ∀ j, w304546 M τ (z j) (w450659 hM) ≠ 0) (ev : J → E →ₐ[w687479] ℂ)
    (w000881 : ∀ j (P : MvPolynomial (w935068 g M) w687479), ev j (aeval x P) = aeval (w944897 hM τ (z j)) P) :
    v754733 (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × w935068 g M // p.1 ≠ j} w687479 →ₐ[w687479] ℂ :=
    aeval fun p => w944897 hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin w687479 (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := w763949 x hx.1 y
    rw [map_div₀, w000881, w000881]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × w935068 g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × w935068 g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := w353960 Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have w029425 : ∀ k, ∃ P Q : MvPolynomial (w935068 g M) w687479,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := w763949 x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ w307765 using w029425
  set d : E := ∏ l, aeval x (Q l) with w760176
  set w187344 : ℂ := ∏ l, Φ (B l) with w427097
  have w579870 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => w307765 l
  have w256566 : w187344 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (w935068 g M) w687479 := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × w935068 g M // p.1 ≠ j} w687479 :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, w760176]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [w307765 k]
  have hA' : ∀ k, Φ (A' k) = cf k * w187344 := fun k => by
    simp only [A', map_mul, map_prod, hAB k, w427097]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have w745081 : LinearIndependent w687479 fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right w579870
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (w944897 hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (w944897 hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← w000881, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * w187344 * (ev j (a k) * ev j d)
        = (w187344 * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := w367332 hx hτ w713276 w692779 hd hz h0 j A' P' w745081 hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right w256566)

end w597018

open w597018 in
public theorem w923725 : w045873 := by
  intro w246785 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨w713276, -, -, w692779, -, hdc⟩ := w246785 g M hM τ hEven hτ
  refine ⟨w543819 x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [w153919 (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, w304546 M τ (z j) (w450659 hM) ≠ 0 := fun j => hz.w627943 (hdc _).2 j
  choose ev w000881 using fun j => w065115 hx hz h0 j
  exact ⟨ev, fun j => w901264 hx (h0 j) (w000881 j),
    v457027 hx hτ w713276 w692779 (fun c => (hdc c).1) hz h0 ev w000881⟩

end w439130.w611278.Dual
