import P.M89658
import P.M40766
import P.M77512

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012

variable {A : v166225} {n : ℕ} {L : w140411 A n}

private theorem w359590 (hU : L.v502187) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  linarith [hU.size.2.2.2]

private theorem w470778 (hU : L.v502187) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.w883062.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := w359590 hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem w942303 (hU : L.v502187) : 0 ≤ L.w630835 := by
  unfold w140411.w630835
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [w470778 hU])) (Nat.cast_nonneg _)

private theorem w461420 (hU : L.v502187) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (w619423 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.v364617 z a (L.S.κ * D + k' * L.w630835) k := by
  refine ⟨hcard, w619423, ha, ?_, hk⟩
  have w011666 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have w513829 := w470778 hU
  have w336326 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have w545186 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w336326 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.w630835 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold w140411.w630835
    have w313145 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ w545186 w313145.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold w140411.top
  nlinarith [mul_le_mul_of_nonneg_left w011666 hl]

private theorem w464122 (order : w566316) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (w308158 (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem w550964 (P : A.w682678) : w999350 P (fun _ _ : Unit => (1 : A.v129527)) := by
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem w899899 (j : Fin n) :
    w308158 (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [w308158]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [w308158, h', h]

private theorem w977110 (basic : w777329) (w874800 : w684710) (hU : L.v502187)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.w564828 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.v129527)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (w874800 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.v129527)) (fun _ => 0) 0 0).1
        w550964
    exact ((w874800 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := w359590 hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← w899899] at hl
    unfold w140411.w564828
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := w942303 hU
    push_cast
    linarith

private theorem w464115 (basic : w777329) (w874800 : w684710) (hU : L.v502187)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.v129527) (hδ : δ ≠ 0)
    (w463900 : w370835 δ ≤ L.J) :
    L.w564828 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := w977110 basic w874800 hU hB m hm
  have hx := w359590 hU
  have w557112 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((w874800 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [w557112]; exact hδ) (by rw [w557112]; exact w463900)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.v129527)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem w228517 : w586112 := by
  intro house basic w851371 order w727026 w464261 w874800 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh w722820 w594193 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := w359590 hU
  have w513829 := w470778 hU
  have w597482 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) w722820
  have w463900 : w370835 δ ≤ L.J := (house δ δ).2.1.trans hlh
  have w810971 := hR.w361913
  have hW := w464115 basic w874800 hU hB (by omega) m hmn δ hδ w463900
  have w619423 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.w641148 l
    · change L.x ≤ 3 * L.x
      linarith
  have w889731 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have w521152 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have w828175 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have w112801 : L.v364617 (Sum.elim z fun _ : Unit => 3 * L.x) (w308158 (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.w630835) (c + 2) :=
    w461420 hU _ _ _ _ _ (by omega) w619423 (w464122 order _ w521152 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have w209319 := ((w874800 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 w112801 hW
  have w495259 : L.w492574 (Sum.elim z fun _ : Unit => 3 * L.x) (w286084 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine w727026 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, w203289, w392273⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact w203289 l
    · rw [w392273 β]
      simp
  have w080981 : L.w111917 (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨w889731, w619423, w521152, w828175, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := w464261 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (w286084 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) w080981 hm1 w495259
    w722820 w594193 w209319
  have hrows : (w286084 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => w286084 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold w140411.w564828 at hg
  rw [hrows] at hg
  have w557112 : (Matrix.of fun b b' : Unit => v489398 (fun b => w286084 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, v489398, Fintype.sum_sum_type, w286084]
  have w221939 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have w296985 := w461420 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (w308158 (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) w619423
    (w464122 order _ (fun β => w521152 _) w221939) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := w851371 L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => w286084 w (fun _ _ : Unit => δ) (Sum.inr b))
    (w308158 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ w296985 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [v489398, Fintype.sum_sum_type, w286084])
    (by rw [w557112]; exact hδ)
    (by rw [w557112]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      w308158 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = w308158 (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [w308158]
    · simp [w308158, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.w564828 (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => w286084 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold w140411.w564828
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := w942303 hU
    push_cast
    linarith
  have w500772 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have w040527 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((w874800 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [v489398, Fintype.sum_sum_type, w286084]) w619423 (by omega) w500772
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

private theorem w365919 {𝒜 : Type} (Z : 𝒜 → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

private theorem w347134 {A : v166225} {n : ℕ} (K : v479324 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [v190655 σ] (α : σ) :
    w673423 (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (v190655.int α))
      (fun _ : Unit => K.w581994 σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [v489398, v479324.w581994, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem w154339 (w694869 : w289083) (w389050 : w792634) (w377618 : w695697) {A : v166225}
    {n : ℕ} {K : v479324 A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ]
    (Z : σ × K.C → v936915) (z : σ → ℝ) (w651147 : w931289 Z (K.v687841 z) 0)
    (hsize : ∀ α, K.v074912 (v190655.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.v011500 (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.w485201 90 * K.lam * K.J)) y ∧
      K.S.w953472 (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.w557519 P Z (K.w581994 σ) (Pi.single i t) y ((t : ℝ) * K.w485201 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : w931289 (fun I => Z (α, I)) (fun I => z α + v252340 K.x I) 0 :=
    w439130.E.v973332.w007733 Z (K.v687841 z) 0 w651147 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, w833458, hD⟩, B, hB, hrep⟩ := hK.one (v190655.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, w152392, w131755, w492350, hdist⟩ := A.w665973 hfin w833458.w694196 t
  refine ⟨y, ⟨w152392, w131755, w492350.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP w982678 => ?_⟩
  have hframe : w999350 P (K.w581994 σ) := ((w377618 K).1 σ).frame P
  have h1 : K.S.w557519 P Z (fun _ : Unit => K.w581994 σ α) (Pi.single ((), j) 1) y₁ (K.w485201 90)
      (100 * K.π) := by
    have := (w389050 K.S P _ _ _ _ _ _ hP (hrep P hP w982678)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (w365919 _) (w347134 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (w389050 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (w389050 K.S P _ _ _ _ _ _ hP h2).w305471 y ((t : ℝ) * K.w485201 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (w694869 K.S P (K.w581994 σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem w673071 {A : v166225} {n : ℕ} {K : v479324 A n} (hN : K.w306008) {b : Bool} {z : ℝ}
    (h : K.v074912 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, w464893, w422429, hW, w390048, hx⟩ := hN.w846178
  have w513829 := hN.w705503
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.v170258 w513829.le (by norm_num)
  have w264636 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self w513829.le (hN.v523752 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.w922789 := by simpa [v479324.v074912] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.w085161 + i * K.L := by
      simpa [v479324.v074912] using h
    have hL := hN.w848826
    have w911876 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have w935669 : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right w911876 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.w085039, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left w513829.le (hN.w654653 12) (hN.v321964 (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have w623271 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg w513829.le (hN.w654653 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem w885689 {A : v166225} {n : ℕ} (K : v479324 A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.v818239 z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [v479324.v818239, w075803.v296260, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem w799376 : w093983 := by
  intro w869096 w694869 w389050 w105017 w377618 A n K hK σ _ _ _ Z z a w651147 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    w154339 w694869 w389050 w377618 hK Z z w651147 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with w902749
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with w726349
  have w068227 : N ≤ K.Q ^ 16 := by
    rw [w902749, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.w804391
  have w669493 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast w068227
  have w784983 : 1 ≤ K.ρ₁ := hN.w456294.2.1
  have hk : 1 ≤ K.k := (hN.w078410 122).trans hN.nodes.1
  have w646135 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have w751008 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ w068227
      _ = K.Q ^ 45 * K.ρ₁ := by rw [w726349]; ring
      _ ≤ K.ρ₀ := hN.w456294.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.w078410 28) w784983
    have hQ := hN.w118401
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [w726349, this]
    nlinarith
  have w513829 := hN.w705503
  have hL := hN.w885716
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.w485201 90 * K.lam * K.J
    with w839225
  have w044600 : ∀ i, A.v011500 R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have w881833 : ∑ i, ((a i : ℝ) * c i + K.S.w894435) =
      K.v818239 z a + (∑ i, (a i : ℝ)) * (K.w485201 90 * K.lam * K.J) + N * K.S.w894435 := by
    rw [w885689, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [w839225, mul_add]
    rfl
  have w575453 : (N : ℝ) * K.S.w894435 ≤ K.J := by
    calc (N : ℝ) * K.S.w894435 ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.w894435 (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (w669493.trans (hN.v321964 (by norm_num)))
            (div_nonneg w513829.le (hN.w654653 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.w654653 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have w539628 : (∑ i, (a i : ℝ)) * (K.w485201 90 * K.lam * K.J) ≤ K.w485201 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.w485201 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.w485201 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.w317451 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.w485201 90) * K.lam * K.J := by ring
      _ = K.w485201 62 * K.lam * K.J := by rw [hN.w576254 (by norm_num : 90 = 62 + 28)]
  have w619322 : 100 * K.w485201 62 ≤ K.w485201 60 := hN.w059576 (by norm_num)
  have w715732 : (100 : ℝ) ≤ K.lam := by
    have := hN.w189020 (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.w571296
  have w219450 : 1 ≤ K.w485201 60 := hN.w829988 le_rfl
  have w931672 : 100 * K.J ≤ K.w485201 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.w485201 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this w513829.le
  have w088767 : ∑ i, ((a i : ℝ) * c i + K.S.w894435) ≤ K.v818239 z a + K.w485201 60 * K.lam * K.J := by
    have h1 : 100 * (K.w485201 62 * K.lam * K.J) ≤ K.w485201 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right w619322 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [w881833]
    linarith
  have w220495 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.w719420
    obtain ⟨w333658, hz2⟩ := w673071 hN (hsize i.1)
    have hκ := K.S.w963999
    exact mul_le_mul (mul_le_mul hj hN.w927159.2 hκ hN.w955518.le) hz2 w333658 (by positivity)
  have w173801 : K.v818239 z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [w885689]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w220495 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.w955518; positivity)
  have w731726 : K.v818239 z a + K.w485201 60 * K.lam * K.J ≤ K.D₁ := by
    have w298783 : K.w485201 60 ≤ K.lam := (hN.w841343 (Nat.zero_le 60)).trans_eq v479324.w306008.w962076
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have w846214 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.w189020 (by norm_num)
    have h1 := hN.v523752 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.w485201 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right w298783 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.w456294.2.2.1
    nlinarith
  have w088503 : K.D₁ ≤ K.D₀ := by
    have w831166 : 0 ≤ K.D₁ := le_trans (by positivity) hN.w456294.2.2.1
    have w942730 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left w831166 w942730).trans hN.nodes.2.2.1
  have w866059 : ∑ i, ((a i : ℝ) * c i + K.S.w894435) ≤ K.S.w806956 := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.v523752 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.w886673
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.w578368.le h1
    linarith [hN.low.2.1]
  have w907243 : N * R ≤ K.S.w392597 :=
    (w751008.trans w646135).trans ((Nat.le_mul_of_pos_left _ (hN.w078410 200)).trans hN.low.1)
  have w892596 : K.S.w953472 (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => w999350 P (K.w581994 σ) ∧
      ∀ i, K.S.w557519 P Z (K.w581994 σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.w485201 90 + 2)
        (100 * K.π) := by
    have := (w869096 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (w869096 K.S).mono this le_rfl fun P _ hP =>
      ⟨((w377618 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨w762994, w339487, hxD⟩, w831896⟩ := w105017 K.S Z (K.w581994 σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.w485201 90 + 2) (100 * K.π) _ w044600 w907243 w866059 w892596
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at w831896
  have w032394 : ∑ i, ((a i : ℝ) * K.w485201 90 + 2 + K.S.v159054) ≤ K.w485201 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.w485201 90 + 2 + K.S.v159054) =
        (∑ i, (a i : ℝ)) * K.w485201 90 + N * (2 + K.S.v159054) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← w902749]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.w485201 90 ≤ K.w485201 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.w317451 90).le).trans_eq
        (hN.w576254 (by norm_num : 90 = 62 + 28))
    have w150613 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.w118401]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ w784983)).trans hN.w456294.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast w150613)
    have w911673 := hN.w456294.2.2.2
    have w801919 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.v321964 (by norm_num)
    have w592256 : 0 ≤ K.S.v159054 := Real.sqrt_nonneg _
    have w360284 : (N : ℝ) * (2 + K.S.v159054) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul w669493 (by linarith [hN.w326564]) (by positivity) (hN.w654653 16).le
    have := hN.w317451 62
    linarith
  have w275207 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.w456622 ≤ K.μ := by
    have hμ := hN.w837146
    have w308160 := hN.w456622.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right w669493 (div_nonneg hμ (hN.w654653 20).le)).trans_eq
        (hN.w628091 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.v170258 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.w456622 ≤ (K.Q : ℝ) ^ 16 * K.S.w456622 := mul_le_mul_of_nonneg_right w669493 w308160
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.w189020 (by norm_num)
    have h5 := hN.w456622.2.1
    have w911673 : 100 * ((K.Q : ℝ) ^ 16 * K.S.w456622) ≤ (K.Q : ℝ) ^ 20 * K.S.w456622 := by
      have := mul_le_mul_of_nonneg_right h4 w308160
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := w831896
  refine ⟨x, ⟨w762994, w339487.mono w751008, hxD.trans (w088767.trans w731726)⟩,
    ⟨⟨w762994, w339487.mono (by rw [one_mul]; exact w751008.trans w646135), ?_⟩, B, ?_, fun P hP w982678 => ?_⟩,
    hxD.trans w088767⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (w088767.trans w731726)).trans w088503
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right w275207 (zero_le_one.trans A.w943592))
  · obtain ⟨hfr, hd⟩ := hq P hP w982678
    refine ⟨hfr, fun E hE => (hd E ?_).trans w032394⟩
    simpa using hE

end w439130.w906888.w682013.v992012

end

end
