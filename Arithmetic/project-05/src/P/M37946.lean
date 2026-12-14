import P.M80970
import P.M81211
import P.M11848

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

namespace w274043

section w265716
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

theorem w266792 (c : ℤ) : w548559.w265716 Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact w548559.w265716.v665726
  | succ i ih => push_cast; exact ih.add w548559.w265716.v122109
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add w548559.w265716.v122109.v480196

theorem w745120 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, w548559.w265716 Φ (γ i) m (c i)) : w548559.w265716 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact w548559.w265716.v122109
  | insert i t w368838 ih =>
    rw [Finset.prod_insert w368838, Finset.sum_insert w368838]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem w724631 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, w548559.w265716 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    w548559.w265716 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine w548559.w265716.v078602 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : w548559.w265716 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    w745120 _ fun n _ => (hU n).pow (a n)
  have h2 := (w266792 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine w548559.w265716.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem w104209 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end w265716

section w703009
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def w880167 : w300491 p (v574918 r) (v129527 K (w049505 r m)) := fun y => if y = v574918.v604374 then w317477 p (w049505 r m) K v574918.v604374 + aeval (w317477 p (w049505 r m) K) (w461374 r)
    else if y = v574918.w277002 then w317477 p (w049505 r m) K v574918.w277002 + aeval (w317477 p (w049505 r m) K) (w109442 r) else w317477 p (w049505 r m) K y
def w966821 : w300491 p (v574918 r) (v129527 K (w049505 r m)) := fun y => if y = v574918.v604374 then w317477 p (w049505 r m) K v574918.v604374 - aeval (w317477 p (w049505 r m) K) (w461374 r)
    else if y = v574918.w277002 then w317477 p (w049505 r m) K v574918.w277002 - aeval (w317477 p (w049505 r m) K) (w109442 r) else w317477 p (w049505 r m) K y

theorem w169585 : w307392 p K r m = ev (p := p) K (w049505 r m) (w880167 p K r m) := rfl
theorem w928551 : w028712 p K r m = ev (p := p) K (w049505 r m) (w966821 p K r m) := rfl
end w703009

theorem w152799 (r : ℕ) : rel r 0 = X v574918.v604374 - w461374 r := rfl
theorem w446459 (r : ℕ) : rel r 1 = X v574918.w277002 - w109442 r := rfl

theorem w004863 {r : ℕ} {A : Type} [CommRing A] {f f' : v574918 r → A}
    (h : ∀ y, y ≠ v574918.v604374 → y ≠ v574918.w277002 → f y = f' y) : aeval f (w461374 r) = aeval f' (w461374 r) ∧ aeval f (w109442 r) = aeval f' (w109442 r) := by
  have hu : ∀ v j, f (v574918.u v j) = f' (v574918.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (v574918.q i) = f' (v574918.q i) := fun i => h _ (by simp) (by simp)
  have w789970 : f v574918.v599770 = f' v574918.v599770 := h _ (by simp) (by simp)
  have hbe : f v574918.v641011 = f' v574918.v641011 := h _ (by simp) (by simp)
  constructor <;> simp [w461374, w109442, w857491, map_prod, hu, hq, w789970, hbe]

end w274043


namespace w274043
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def w760662 (r : ℕ) : Finset (v574918 r) := {v574918.v604374, v574918.w277002}
def w870298 (r : ℕ) (l : v574918 r) : ℕ := if l ∈ w760662 r then 1 + 6 * r ^ 4 else 1
def w190049 (r : ℕ) (l : v574918 r) : ℕ := if l ∈ w760662 r then 1 else 0

theorem w775342 : (v574918.w277002 : v574918 r) ≠ v574918.v604374 := by simp

theorem w102640 {y : v574918 r} (ha : y ≠ v574918.v604374) (hb : y ≠ v574918.w277002) : w966821 p K r m y = w317477 p (w049505 r m) K y := by
  simp [w966821, ha, hb]
theorem w052798 {y : v574918 r} (ha : y ≠ v574918.v604374) (hb : y ≠ v574918.w277002) : w880167 p K r m y = w317477 p (w049505 r m) K y := by
  simp [w880167, ha, hb]
theorem w304127 : w966821 p K r m v574918.v604374 = aeval (w317477 p (w049505 r m) K) (rel r 0) := by
  simp [w966821, w152799, map_sub]
theorem w358935 : w966821 p K r m v574918.w277002 = aeval (w317477 p (w049505 r m) K) (rel r 1) := by
  simp [w966821, w446459, map_sub, w775342]
theorem w391017 : w880167 p K r m v574918.v604374 = w317477 p (w049505 r m) K v574918.v604374 + aeval (w317477 p (w049505 r m) K) (w461374 r) := by
  simp [w880167]
theorem w975274 : w880167 p K r m v574918.w277002 = w317477 p (w049505 r m) K v574918.w277002 + aeval (w317477 p (w049505 r m) K) (w109442 r) := by
  simp [w880167, w775342]

theorem w734344 (Q : v129527 K (w049505 r m)) : w028712 p K r m (w307392 p K r m Q) = Q := by
  set φ : v129527 K (w049505 r m) →+* v129527 K (w049505 r m) := (w028712 p K r m : v129527 K (w049505 r m) →+* v129527 K (w049505 r m)) with hφ
  set U := w317477 p (w049505 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (w966821 p K r m l) := fun l => w920867 (K := K) (dep := w049505 r m) (w966821 p K r m) l
  have hR : ∀ R : MvPolynomial (v574918 r) ℤ, aeval (w966821 p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R w184270
    rw [w104209 (WittVector.map φ) U R, w104209 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← w104209 (WittVector.truncate (m + 1)) (w966821 p K r m) R, w184270]
  have w533920 := (w004863 (f := w966821 p K r m) (f' := U) fun y ha hb => w102640 ha hb)
  have h : ∀ l, WittVector.truncate (w049505 r m l) (w300491.map φ (w880167 p K r m) l) =
      WittVector.truncate (w049505 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (w880167 p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = v574918.v604374
    · subst ha
      rw [w391017, map_add, map_add, hR _ w533920.1, hT]
      rw [show w966821 p K r m v574918.v604374 = U v574918.v604374 - aeval U (w461374 r) by simp [w966821, U], map_sub, sub_add_cancel]
    by_cases hb : l = v574918.w277002
    · subst hb
      rw [w975274, map_add, map_add, hR _ w533920.2, hT]
      rw [show w966821 p K r m v574918.w277002 = U v574918.w277002 - aeval U (w109442 r) by simp [w966821, U, w775342], map_sub, sub_add_cancel]
    rw [w052798 ha hb, hT, w102640 ha hb]
  calc w028712 p K r m (w307392 p K r m Q) = ev K (w049505 r m) (w300491.map φ (w880167 p K r m)) Q := by
        rw [w169585]; exact w968919 _ _ _
    _ = ev K (w049505 r m) U Q := by rw [w480998 h]
    _ = Q := w323136 Q

theorem w646337 (j : ℕ) (hj : j < m + 1) :
    w028712 p K r m (X ⟨(v574918.v604374, j), hj⟩) = (w479220 p K r m 0).coeff j := by
  rw [w928551]
  refine (w695311 (p := p) (K := K) (dep := w049505 r m) (w966821 p K r m) ⟨(v574918.v604374, j), hj⟩).trans ?_
  show (w966821 p K r m v574918.v604374).coeff j = _
  rw [w304127]; rfl

theorem w057582 (j : ℕ) (hj : j < m + 1) :
    w028712 p K r m (X ⟨(v574918.w277002, j), hj⟩) = (w479220 p K r m 1).coeff j := by
  rw [w928551]
  refine (w695311 (p := p) (K := K) (dep := w049505 r m) (w966821 p K r m) ⟨(v574918.w277002, j), hj⟩).trans ?_
  show (w966821 p K r m v574918.w277002).coeff j = _
  rw [w358935]; rfl

theorem w088875 (y : v574918 r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ v574918.v604374) (hb : y ≠ v574918.w277002) :
    w028712 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [w928551]
  refine (w695311 (p := p) (K := K) (dep := w049505 r m) (w966821 p K r m) ⟨(y, j), hj⟩).trans ?_
  show (w966821 p K r m y).coeff j = _
  rw [w102640 ha hb]
  exact w357961.w560388.w846893.w711854.w181528 (p := p) (K := K) (dep := w049505 r m) (l := y) hj

end Main
end w274043

namespace w274043
section w943908
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w974542 {T : Finset (v574918 r)} {g : v574918 r → ℕ} {z : w300491 p (v574918 r) (v129527 K (w049505 r m))}
    (hz : ∀ l, w548559.w265716 (w100584 p (w049505 r m) K (m + 1) T) (g l) m (z l))
    {A : v129527 K (w049505 r m)} {γ : ℝ} (hA : A ∈ w271546 p (w049505 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (w049505 r m) z A ∈ w271546 p (w049505 r m) K (w502878 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := w566167 (Q := A) (w100584 p (w049505 r m) K (m + 1) T) w270500.w994173 w270500.w475253 (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := w606670.1 hA a ha
      rw [w723958] at h2
      have e : ∑ l, (g l : ℝ) * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ (w049505 r m l)) =
          (∑ l, (g l : ℝ) * (w731930 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [w049505]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := w270500.w957321 (fun _ => le_rfl) h1
  refine w606670.2 fun a ha => (w606670.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem w753978 (T : Finset (v574918 r)) (l : v574918 r) :
    w548559.w265716 (w100584 p (w049505 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (w317477 p (w049505 r m) K l) :=
  (w278581 (p := p) (dep := w049505 r m) (K := K) (n := m + 1) T l m).v712382 (by split_ifs <;> simp)

theorem w928439 (l : v574918 r) :
    w548559.w265716 (w100584 p (w049505 r m) K (m + 1) Finset.univ) 1 m (w317477 p (w049505 r m) K l) :=
  (w753978 (p := p) (K := K) Finset.univ l).v712382 (by simp)

theorem w793538 (hr : 2 ≤ r) : (w461374 r).totalDegree ≤ 6 * r ^ 4 ∧ (w109442 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have w986238 : w461374 r = X v574918.v604374 - rel r 0 := by rw [w152799]; ring
  have w779527 : w109442 r = X v574918.w277002 - rel r 1 := by rw [w446459]; ring
  constructor
  · rw [w986238]; refine (totalDegree_sub _ _).trans (max_le ?_ (w377874 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [w779527]; refine (totalDegree_sub _ _).trans (max_le ?_ (w377874 hr 1).1); rw [totalDegree_X]; exact h1

theorem w391367 (f : MvPolynomial (v574918 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    w548559.w265716 (w100584 p (w049505 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (w317477 p (w049505 r m) K) f) :=
  (w724631 w270500.w994173 zero_le_one w928439 f).mono w270500.w994173
    (by rw [mul_one]; exact_mod_cast hf)

theorem w365735 (hr : 2 ≤ r) (x : ℝ) (Q : v129527 K (w049505 r m)) (hQ : Q ∈ w271546 p (w049505 r m) K 1 x) :
    w028712 p K r m Q ∈ w271546 p (w049505 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, w548559.w265716 (w100584 p (w049505 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (w966821 p K r m l) := by
    intro l
    by_cases ha : l = v574918.v604374
    · subst ha; rw [w304127]; exact w391367 _ (w377874 hr 0).1
    by_cases hb : l = v574918.w277002
    · subst hb; rw [w358935]; exact w391367 _ (w377874 hr 1).1
    rw [w102640 ha hb]
    exact (w928439 l).mono w270500.w994173 h1
  have := w270500.w435199 (fun _ => le_rfl) hz hQ
  rw [w928551]
  convert this using 2
  push_cast; ring

theorem w938581 (hr : 2 ≤ r) (x y : ℝ) (Q : v129527 K (w049505 r m)) (hy : 0 ≤ y) (hx : Q ∈ w271546 p (w049505 r m) K 1 x)
    (hab : Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v604374, v574918.w277002}) y) :
    w307392 p K r m Q ∈ w271546 p (w049505 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      w307392 p K r m Q ∈ w271546 p (w049505 r m) K (w502878 {v574918.v604374, v574918.w277002}) y := by
  set U := w317477 p (w049505 r m) K
  obtain ⟨w533920, hRb⟩ := w793538 hr
  have w911673 : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, w548559.w265716 (w100584 p (w049505 r m) K (m + 1) Finset.univ) (w870298 r l) m (w880167 p K r m l) := by
      intro l
      by_cases ha : l = v574918.v604374
      · subst ha
        have hg : ((w870298 r v574918.v604374 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [w870298, w760662]
        rw [hg, w391017]
        refine ((w928439 _).mono w270500.w994173 (by linarith)).add
          ((w391367 (w461374 r) w533920).mono w270500.w994173 (by push_cast; linarith))
      by_cases hb : l = v574918.w277002
      · subst hb
        have hg : ((w870298 r v574918.w277002 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [w870298, w760662]
        rw [hg, w975274]
        refine ((w928439 _).mono w270500.w994173 (by linarith)).add
          ((w391367 (w109442 r) hRb).mono w270500.w994173 (by push_cast; linarith))
      have hg : ((w870298 r l : ℕ) : ℤ) = 1 := by simp [w870298, w760662, ha, hb]
      rw [hg, w052798 ha hb]
      exact w928439 l
    have hA : Q ∈ w271546 p (w049505 r m) K (fun l => ((w870298 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine w606670.2 fun a ha => ?_
      have h1 := w606670.1 hx a ha
      have h2 := w606670.1 hab a ha
      have e : v957260 p (fun l => ((w870298 r l : ℕ) : ℝ)) a = v957260 p 1 a + 6 * (r : ℝ) ^ 4 * v957260 p (w502878 {v574918.v604374, v574918.w277002}) a := by
        rw [w723958, w723958, w723958, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) <;> simp [w870298, w760662, w502878, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := w974542 hz hA
    rw [w270500.w263582] at this
    rw [w169585]; exact this
  · set U' : v574918 r → WittVector p (v129527 K (w049505 r m)) := fun s => if s ∈ w760662 r then 0 else U s
    have hU' : ∀ s, w548559.w265716 (w100584 p (w049505 r m) K (m + 1) (w760662 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ w760662 r
      · simp only [U', if_pos hs]; exact w548559.w265716.v665726
      · simp only [U', if_neg hs]; exact (w753978 (w760662 r) s).v712382 (by simp [hs])
    have hcong : ∀ y, y ≠ v574918.v604374 → y ≠ v574918.w277002 → U y = U' y := fun y ha hb => by simp [U', w760662, ha, hb]
    have h0 : ∀ R : MvPolynomial (v574918 r) ℤ, aeval U R = aeval U' R →
        w548559.w265716 (w100584 p (w049505 r m) K (m + 1) (w760662 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (w724631 w270500.w994173 le_rfl hU' R).mono w270500.w994173 (by simp)
    have hc := w004863 hcong
    have hz : ∀ l, w548559.w265716 (w100584 p (w049505 r m) K (m + 1) (w760662 r)) (w190049 r l) m (w880167 p K r m l) := by
      intro l
      by_cases ha : l = v574918.v604374
      · subst ha
        have hg : ((w190049 r v574918.v604374 : ℕ) : ℤ) = 1 := by simp [w190049, w760662]
        rw [hg, w391017]
        exact ((w753978 (w760662 r) _).v712382 (by simp [w760662])).add (h0 _ hc.1)
      by_cases hb : l = v574918.w277002
      · subst hb
        have hg : ((w190049 r v574918.w277002 : ℕ) : ℤ) = 1 := by simp [w190049, w760662]
        rw [hg, w975274]
        exact ((w753978 (w760662 r) _).v712382 (by simp [w760662])).add (h0 _ hc.2)
      rw [w052798 ha hb]
      exact (w753978 (w760662 r) l).v712382 (by simp [w190049])
    have hw : (fun l => ((w190049 r l : ℕ) : ℝ)) = w502878 (w760662 r) := by
      funext l; simp only [w190049, w502878]; split_ifs <;> simp
    have := w974542 hz (hw ▸ hab)
    rw [w169585]; exact this

end w943908
end w274043

theorem w584563 : w595024 := by
  intro p _ r m hr
  refine ⟨fun Q => w274043.w734344 Q, fun j hj => ⟨w274043.w646337 j hj, w274043.w057582 j hj⟩,
    fun y j hj ha hb => w274043.w088875 y j hj ha hb, fun x Q _ hQ => w274043.w365735 hr x Q hQ,
    fun x y Q hy hx hab => w274043.w938581 hr x y Q hy hx hab⟩

end w439130.A
