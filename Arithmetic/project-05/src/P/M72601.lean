module
public import P.M11521
public import P.M62924
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580
open w037203

private theorem w077248 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w573381⟩

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [v294081.val, ha]

private theorem w084335 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [w557432 z ha, w557432 z hc, w557432 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem w479401 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (v038148 a) ≤ w.bound (v038148 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : v038148 c = v038148 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (v038148 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (v038148 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem w733635 : w037203 := by
  intro hPL G G' w922230 hL hC w790002 g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := w922230.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := w293780 hP
  obtain ⟨w430589, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | w854558 g (P.x ∘ T) f}
  have : Fintype S := w430589.fintype
  have w560680 : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have w618864 : g ≤ g₁ := hG.w016201 4 g
  have w624352 : G g₁ ≤ G' g := w922230.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, w854558 (G^[3] g) (P.x ∘ T) (P.w965591 fun i => (u i : P.K)) ∧
      w854558 (G^[4] g) (P.x ∘ T) (b * P.w965591 fun i => (u i : P.K)) :=
    fun u => w533009 hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.v049081 (i := 1) (by simpa using w560680) (hn.trans (hG.w016201 1 g))) (by norm_num)
  have w261015 : E.w889322 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans w618864, by simpa using hs.trans w618864,
      fun l => w077248 w618864 (ht l)⟩
  have hFc : E.w889322 g₁ fun u : Fin P.n → S => b * P.w965591 fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans w618864, hcard, fun u => (hsize u).2⟩
  have w107972 : ∀ O : ValuationSubring E.K, w032380 O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.w965591 fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : w845992 (G g₁) E.y z := fun f hf => hz f (w077248 w624352 hf)
  obtain ⟨j, hj⟩ := w790002 E g₁ (Fin s) (Fin P.n → S) t _ w261015 hFc w107972 F z w hgen
    fun l => (hw l).trans (w479401 hPL w w618864)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have w203463 : b ∈ z.A := hz b (w077248 (w922230.le (i := 0) le_rfl (by norm_num)) hb)
  have w817069 : P.w965591 u ∈ z.A := hz _ (w077248 (w922230.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have w239942 := (hPL F).1 w
  have w667311 := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (v038148 (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.w965591 u))) := by
    rw [← (w239942 _ _).1, ← w084335 z w203463 w817069]
    exact hj
  have hB1 : 1 ≤ w.bound (v038148 (G g₁)) := (w667311 _ 1).1
  have hnb := (w239942 (z.val b) 1).2.2.1
  have w273250 := (w239942 (z.val (P.w965591 u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.w965591 u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have w055743 : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have w632629 : 0 < w.norm (z.val (P.w965591 u)) :=
    lt_of_le_of_ne w273250 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, v767216, ((w239942 0 1).2.2.2.1).2 rfl] at w632629
    exact lt_irrefl _ w632629
  · have w463900 : 0 ≤ Real.log (w.bound (v038148 (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.w965591 u))) := by
      rw [← Real.log_mul (by positivity) w055743.ne', ← Real.log_mul (by positivity) w632629.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have w808111 := Real.log_le_log (by positivity) (w479401 hPL w w624352)
    linarith

end w439130.v875870
