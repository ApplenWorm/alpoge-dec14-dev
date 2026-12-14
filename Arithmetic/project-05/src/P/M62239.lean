module
public import P.M30898
public import P.M11521
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w779998
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580
open w439130.v875870 w439130.v875870.w037203

private theorem w077248 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w573381⟩

private theorem w124667 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => w077248 h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [v294081.val, ha]

private theorem w084335 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [w557432 z ha, w557432 z hc, w557432 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem w858737 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [w557432 z ha, w557432 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem w636136 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem w479401 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (v038148 a) ≤ w.bound (v038148 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : v038148 c = v038148 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (v038148 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (v038148 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem w790713 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hT : w798481.w360299 P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : w854558 g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, w854558 (G g) (P.x ∘ T) (u l)) :
    w854558 (G^[4] g) (P.x ∘ T) (P.w965591 u) ∧
      w854558 (G^[6] g) (P.x ∘ T) (c * P.w965591 u ^ e) := by
  classical
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.w016201 1 g
  have hx0 : w854558 g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have w513829 : w854558 (G^[4] g) (P.x ∘ T) (P.w965591 u) :=
    (w533009 hG hL (w124667 hg1 hP) hT (w077248 hg1 hx0) hu).1
  refine ⟨w513829, ?_⟩
  have h0 : w854558 (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (w077248 (hG.w016201 3 g) hx0)
      (w077248 (hG.w016201 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have w462571 : w854558 (G^[5] g) (P.x ∘ T) (P.w965591 u ^ e) := by
    have w557112 := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.w965591 u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.w016201 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact w513829
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w557112
    rw [Function.iterate_succ_apply']
    exact w557112
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (w077248 (hG.w016201 5 g) hc) w462571).2.1

end w439130.v875870.w604267.w779998

namespace w439130.v875870.w604267
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580
open w439130.v875870 w439130.v875870.w037203 w779998

theorem w157101 : w779998 := by
  classical
  intro hPL G G' w922230 hL hC w790002 hDF g P T s n e t b hP hT hs hn he ht hb w055743 w157548 F _ _ z w hz hw
  have hG := w922230.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have w683593 := w293780 hP
  have hg1 : g ≤ G g := hG.w016201 1 g
  obtain ⟨w430589, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using w683593.trans hg1)
  let S : Set P.K := {f | w854558 (G g) (P.x ∘ T) f}
  have : Fintype S := w430589.fintype
  have w560680 : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.w965591 (fun l => (u l : P.K)) ≠ 0} × Fin n
  let w002935 : ι → P.K := fun j => b j.2 * P.w965591 (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have w618864 : g ≤ g₁ := hG.w016201 6 g
  have w624352 : G g₁ ≤ G' g := w922230.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), w854558 (G^[4] g) (P.x ∘ T) (P.w965591 fun l => (u l : P.K)) ∧
      w854558 g₁ (P.x ∘ T) (b i * P.w965591 (fun l => (u l : P.K)) ^ e) :=
    fun u i => w790713 hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.v904578 (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.w016201 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.v049081 (i := 2) w560680 (w683593.trans (hG.w016201 2 g))
  have w261015 : E.w889322 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using w683593.trans w618864, by simpa using hs.trans w618864,
      fun l => w077248 w618864 (ht l)⟩
  have hFc : E.w889322 g₁ w002935 :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using w683593.trans w618864, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have w107972 : ∀ O : ValuationSubring E.K, w032380 O t → ∃ j, 1 ≤ O.valuation (w002935 j) := by
    intro O hO
    obtain ⟨u, i, hu, w632629, h1⟩ := hDF g P T s n e t b hP hT he ht hb w055743 w157548 O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, w632629⟩, i), h1⟩
  have hgen : w845992 (G g₁) E.y z := fun f hf => hz f (w077248 w624352 hf)
  obtain ⟨⟨⟨u, w632629⟩, i⟩, hj⟩ := w790002 E g₁ (Fin s) ι t w002935 w261015 hFc w107972 F z w hgen
    fun l => (hw l).trans (w479401 hPL w w618864)
  have hGG' : G g ≤ G' g := w922230.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => w077248 hGG' (u l).2, w632629, ?_⟩
  have w203463 : b i ∈ z.A := hz _ (w077248 (hg1.trans hGG') (hb i))
  have w817069 : P.w965591 (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (w077248 (w922230.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (v038148 (G g₁)) * w.norm (z.val (b i * P.w965591 (fun l => (u l : P.K)) ^ e)) at hj
  rw [w084335 z w203463 (z.A.pow_mem w817069 e), (hl _ _).1, w858737 z w817069, w636136 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.w965591 fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (w479401 hPL w w624352) hX)

end w439130.v875870.w604267
