import P.M53904
import P.M44118
import P.M81211

open MvPolynomial
open w357961.w560388.w846893 w357961.w560388.w846893.w295993

namespace w439130.w286904

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem w971017 (a : v174850 (w158898 2 (m + 1))) :
    v957260 p 1 a = v957260 p (w502878 {0}) a + v957260 p (w502878 {1}) a := by
  simp [w723958, w502878, Fin.sum_univ_two]

private theorem w126326 (P : v129527 K (w158898 2 (m + 1))) :
    w586601 p K m (w195560 (WittVector p K) 0) P = P := by
  rw [w586601, show w195560 (WittVector p K) 0 = 1 from rfl, w548559.v834731, w323136]

private def w448449 : Fin 2 → Fin 2 := ![1, 0]

private theorem w476095 : Function.Injective w448449 := by decide

private theorem w320441 (P : v129527 K (w158898 2 (m + 1))) :
    w586601 p K m (w195560 (WittVector p K) 1) P =
      rename (w270500.w405203 (dep := w158898 2 (m + 1)) w448449 fun _ => rfl) P := by
  have huni : w317477 p (w158898 2 (m + 1)) K = ![w317477 p (w158898 2 (m + 1)) K 0, w317477 p (w158898 2 (m + 1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact : w548559.v089970 (w195560 (WittVector p K) 1) (w317477 p (w158898 2 (m + 1)) K) =
      fun k => w317477 p (w158898 2 (m + 1)) K (w448449 k) := by
    rw [huni, w163416]
    funext k; fin_cases k <;> rfl
  rw [w586601, hact, w270500.w195429]

private theorem w207426 {P : v129527 K (w158898 2 (m + 1))} {γ : ℝ}
    (h : w586601 p K m (w195560 (WittVector p K) 1) P ∈ w360719 p _ K (w502878 {0}) γ) {a : v174850 (w158898 2 (m + 1))}
    (ha : a ∈ P.support) : γ ≤ v957260 p (w502878 {1}) a := by
  classical
  have hinj : Function.Injective (w270500.w405203 (dep := w158898 2 (m + 1)) w448449 fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x : v973332 (w158898 2 (m + 1)) => x.1) hvw
    simp only [w270500.w405203, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (w476095 h1.1) h1.2)
  rw [w320441] at h
  have hmem := w910113.1 h _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [w270500.w772912] at hmem
  have hω : (fun k => w502878 {(0 : Fin 2)} (w448449 k)) = w502878 {1} := by
    funext k; fin_cases k <;> simp [w502878, w448449]
  rwa [hω] at hmem

private theorem w328241 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (e : ℕ) (Q : v129527 K (w158898 2 (m + 1))) :
    ev K _ (w213036 p K m e) (w586601 p K m B' Q) = ev K _ (w548559.v089970 B' (w213036 p K m e)) Q := by
  rw [w586601, w968919 (ev K _ (w213036 p K m e))]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  rw [w300491.map, w548559.v252849]
  exact w548559.w325968 B' (fun i => w920867 (w213036 p K m e) i) l

private theorem w384073 (v : Fin 3) (e : ℕ) :
    w296434 p K m v e = w548559.v089970 (w195560 (WittVector p K) v) (w213036 p K m e) := by
  have w759487 : ∀ {ι : Type} (z : w300491 p ι (v129527 K (w158898 3 (m + 1)))), w300491.map (RingHom.id _) z = z :=
    fun z => funext fun l => WittVector.ext fun j => by simp [w300491.map]
  have h := w710588 (p := p) (K := K) (m := m) (RingHom.id _) v e
  rw [w759487, w759487] at h
  exact h

private theorem w653136 {σ : Type} [DecidableEq σ] {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (h : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := h
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left, one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

theorem w250288 : w260038 := by
  intro hex hloc w197245 p _ K _ _ m D i N T hT hm hi w080981
  obtain ⟨P, hP0, hPN, w403388⟩ := hex p K m 3 D i N T (w195560 (WittVector p K)) (by norm_num) hT hm hi w080981
  refine ⟨P, hP0, hPN, fun j => w606670.2 fun a ha => ?_, fun v e hpe => ?_⟩
  ·
    have hsum := w971017 (p := p) a
    rw [w423200.1 hPN a ha] at hsum
    fin_cases j
    · have h1 := w207426 (w403388 1).1 ha
      show v957260 p (w502878 {0}) a ≤ _
      linarith
    · have h0 := w910113.1 (w403388 0).1 a (by rwa [w126326])
      show v957260 p (w502878 {1}) a ≤ _
      linarith
  ·
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have w003287 := (w403388 v).2 e he
    have w850282 := hloc p K m e _ _ hpe w003287
    rw [w328241] at w850282
    refine w201001.2 fun I b hb => ?_
    have hd := w197245 p K m (v761929 (WittVector p K) v) (w195560 (WittVector p K) v) e _ P I
      (w749310 _ v) w850282
    rw [w384073] at hb
    have hle := w653136 hd hb
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have w795580 : v957260 p 1 I = ((w731930 p I 0 : ℝ) + w731930 p I 1) / (p : ℝ) ^ m := by
      rw [w723958, Fin.sum_univ_two]
      field_simp
      simp only [w158898, Pi.one_apply, pow_succ]
      ring
    have w895881 : (0 : ℝ) ≤ (w731930 p I 0 : ℝ) + w731930 p I 1 := by positivity
    show (_ : ℝ) ≤ _
    rw [le_div_iff₀ hq, sub_mul, w795580, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle'
    nlinarith

end w439130.w286904
