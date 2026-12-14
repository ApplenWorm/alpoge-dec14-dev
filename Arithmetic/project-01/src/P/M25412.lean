import Mathlib
import P.M86150

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w425081

open Finset

noncomputable section

theorem w637557 {n : ℕ} (P : w558414 n) (u : ℂ) (hu : u ∈ v017302) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : w221971 u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, w682405, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.w134588 k (w221971 u) hq
  have h2 := P.w973946
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (w221971 u)).im := by
    simp [w558414.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem w543458 (E X z s : ℕ) (hz2 : 2 ≤ z) (w714430 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have w354342 : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := w354342.symm

def w236950 {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem w059279 {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ w236950 T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [w236950, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [w236950, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem w362140 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem w336217 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← w362140 m s, ← w362140 m' s, h]

theorem w590960 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [w362140]

end

end w099071.H.w425081

namespace w099071.H

open w099071.H.w425081 Finset

theorem w720454 (w984677 : w323488) (h1b : w158717) (h2 : v342601) : w836303 := by
  classical
  intro n P S i k i' k' v1 v2 w421579 x z δ hconst w360252 hv1 w840727 w929300 w416164 w291978 w935674 hrel w881007
    w890153 w553095 hz2 w714430 hδ w659003 J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := v195999 S i k i' k' with hT
  have w000418 : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ w421579, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (w935674 (Finset.mem_coe.2 hu))⟩
  have w920028 : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have w588651 : ∀ (a : Fin n), ∀ u ∈ w421579, 0 < (P.β u a).im :=
    fun a u hu => w637557 P u (w935674 (Finset.mem_coe.2 hu)) a
  have w922282 : v1 ∈ T := w920028 v1 w360252 (by rcases hv1 with h | h <;> simp [h])
  have w218930 : v2 ∈ T := w920028 v2 w416164 (by rcases w291978 with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases w291978 with h | h
    · exact w840727 h
    · exact w929300 h
  have w494936 : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, w218930⟩
  set w074002 := (T.erase v1).erase v2 with w944431
  have w990578 : w074002.card + 2 = T.card := by
    rw [w944431, Finset.card_erase_of_mem w494936, Finset.card_erase_of_mem w922282]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, w922282⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem w922282
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, w494936⟩
      omega
    omega
  have w212273 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have w560602 := Finset.card_singleton k'
    omega
  have w087246 : w248749 P.β w421579 x (T.erase v1) v1 := by
    refine w430254 n P.β w421579 x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨w588651 i u hu, w588651 k u hu⟩)
      hrel w890153 (fun hik w182117 => w000418 i _ (fun hiS => Finset.mem_erase.2 ⟨?_, w920028 i hiS (by simp)⟩))
      (fun hik w731994 => w000418 k _ (fun w302204 => Finset.mem_erase.2 ⟨?_, w920028 k w302204 (by simp)⟩))
    · rw [w182117]; exact hik
    · rw [w731994]; exact fun h => hik h.symm
  have w105579 : w248749 P.β w421579 x w074002 v2 := by
    refine w430254 n P.β w421579 x 1 i' k' v2 w074002 w291978 (fun u hu => ⟨w588651 i' u hu, w588651 k' u hu⟩)
      w881007 w553095 (fun hik w182117 => w000418 i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => w840727 h.symm, w920028 i' hiS (by simp)⟩⟩))
      (fun hik w731994 => w000418 k' _ (fun w302204 => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => w929300 h.symm, w920028 k' w302204 (by simp)⟩⟩))
    · rw [w182117]; exact hik
    · rw [w731994]; exact fun h => hik h.symm
  have r1 := w062789 n P.β w421579 x (T.erase v1) v1 (8 * E) E w087246
  rw [Finset.insert_erase w922282] at r1
  have r2 := w062789 n P.β w421579 x w074002 v2 (8 * E + E) (2 * E) w105579
  rw [w944431, Finset.insert_erase w494936] at r2
  have w080042 := w713628 P.β w421579 x (8 * E + E + 2 * E) (2 * (2 * E)) w074002
  have w773159 := h2 n P.β w421579 x z δ (8 * E + E + 2 * E) hδ w659003
  have w126696 := w984677 z δ (8 * E + E + 2 * E) (by omega) w714430 hδ
  have hrank : Module.finrank ℂ (w133640 P.β w421579 x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ w074002.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← w944431] at r2
    calc Module.finrank ℂ (w133640 P.β w421579 x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (w133640 P.β w421579 x (8 * E + E + 2 * E) (2 * (2 * E)) w074002)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ w074002.card *
            Module.finrank ℂ (w133640 P.β w421579 x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ w074002.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := w773159.trans w126696
          have w911673 := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ w074002.card) this
          omega
  have w286232 : (E + 1) ^ (z - 2) ≤ (w118272 J' (8 * E)).card := by
    have w713276 : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E w713276
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have w728164 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, w728164]
    omega
  have hlt := w543458 E (δ ^ 8) z w074002.card hz2 w714430 (by omega) hK
  let W := w133640 P.β w421579 x (8 * E) E T
  let ι := w955148 J' (8 * E) × (T → Fin (E + 1))
  have w179842 : Fintype.card ι = (w118272 J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let w002935 : ι → W := fun q => ⟨fun u : w421579 => mono P.β x q.1.1 (w236950 T (fun s => (q.2 s : ℕ))) u,
    w809505 P.β w421579 x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [w236950, hk])
      (fun k => by
        unfold w236950
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have w887369 : ∀ (q : ι) (u : w421579), ((w002935 q : W) : w421579 → ℂ) u =
      mono P.β x q.1.1 (w236950 T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [w179842]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (w074002.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (w118272 J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [w990578]
          exact Nat.mul_le_mul_right _ w286232
  have w804191 : ¬ LinearIndependent ℂ w002935 := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, w190203⟩ := Fintype.not_linearIndependent_iff.1 w804191
  have hg' : ∀ u : w421579, ∑ q : ι, g q * mono P.β x q.1.1 (w236950 T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : w421579 → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, w887369] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ w118272 J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : w955148 J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact w190203 hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (w336217 h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ w118272 J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with w424745
      · rw [← w424745, w362140]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (w118272 J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, w590960]
    simp only [mono, w059279]
    ring

end w099071.H
