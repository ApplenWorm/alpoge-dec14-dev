import P.M80614
import P.M50092
import P.M81211
import P.M14500
import P.M92309

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

section w363142

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

private theorem w266792 (c : ℤ) : w548559.w265716 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using w548559.w265716.v665726
  | succ i ih => push_cast; exact ih.add w548559.w265716.v122109
  | pred i ih => simpa [sub_eq_add_neg] using ih.add w548559.w265716.v122109.v480196

private theorem w745120 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, w548559.w265716 Φ (γ i) m (c i)) : w548559.w265716 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w548559.w265716.v122109
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem w724631 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, w548559.w265716 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    w548559.w265716 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine w548559.w265716.v078602 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : w548559.w265716 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    w745120 _ fun n _ => (hU n).pow (a n)
  have h2 := (w266792 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact w548559.w265716.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end w363142

private theorem w104209 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def w986991 : w300491 p (w439130.v896959.v574918 r) (v129527 K (w732678 r m)) := fun y =>
  if y = w439130.v896959.v574918.v604374 then
    w317477 p (w732678 r m) K w439130.v896959.v574918.v604374 + aeval (w317477 p (w732678 r m) K) (w200152
            r)
  else if y = w439130.v896959.v574918.w277002 then
    w317477 p (w732678 r m) K w439130.v896959.v574918.w277002 + aeval (w317477 p (w732678 r m) K) (w825678
            r)
  else w317477 p (w732678 r m) K y

private def w053062 : w300491 p (w439130.v896959.v574918 r) (v129527 K (w732678 r m)) := fun y =>
  if y = w439130.v896959.v574918.v604374 then
    w317477 p (w732678 r m) K w439130.v896959.v574918.v604374 - aeval (w317477 p (w732678 r m) K) (w200152
            r)
  else if y = w439130.v896959.v574918.w277002 then
    w317477 p (w732678 r m) K w439130.v896959.v574918.w277002 - aeval (w317477 p (w732678 r m) K) (w825678
            r)
  else w317477 p (w732678 r m) K y

private theorem w312004 :
    w307392 p K r m = ev (p := p) K (w732678 r m) (w986991 p K r m) := rfl

private theorem w776791 :
    w185973 p K r m = ev (p := p) K (w732678 r m) (w053062 p K r m) := rfl

end Points

private theorem w063502 (r : ℕ) : w439130.v896959.rel r 0 = X w439130.v896959.v574918.v604374 - w200152 r := rfl

private theorem w955926 (r : ℕ) : w439130.v896959.rel r 1 = X w439130.v896959.v574918.w277002 - w825678 r := rfl

private theorem w210573 {r : ℕ} {A : Type} [CommRing A] {f f' : w439130.v896959.v574918 r → A}
    (h : ∀ y, y ≠ w439130.v896959.v574918.v604374 → y ≠ w439130.v896959.v574918.w277002 → f y = f' y) :
    aeval f (w200152 r) = aeval f' (w200152 r) ∧
      aeval f (w825678 r) = aeval f' (w825678 r) := by
  have hu : ∀ v j, f (w439130.v896959.v574918.u v j) = f' (w439130.v896959.v574918.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (w439130.v896959.v574918.q i) = f' (w439130.v896959.v574918.q i) :=
      fun i => h _ (by simp) (by simp)
  have w789970 : f w439130.v896959.v574918.v599770 = f' w439130.v896959.v574918.v599770 := h _ (by simp) (by simp)
  have hbe : f w439130.v896959.v574918.v641011 = f' w439130.v896959.v574918.v641011 := h _ (by simp) (by simp)
  constructor <;> simp [w200152, w825678, w439130.v896959.w857491, map_prod, hu, hq, w789970, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem w644915 {y : w439130.v896959.v574918 r} (ha : y ≠ w439130.v896959.v574918.v604374) (hb : y ≠
    w439130.v896959.v574918.w277002) :
    w986991 p K r m y = w317477 p (w732678 r m) K y ∧
      w053062 p K r m y = w317477 p (w732678 r m) K y := by
  simp [w986991, w053062, ha, hb]

private theorem w257005 :
    w053062 p K r m w439130.v896959.v574918.v604374 = w601466 p K r m 0 := by
  simp [w053062, w601466, w063502, map_sub]

private theorem w793821 :
    w053062 p K r m w439130.v896959.v574918.w277002 = w601466 p K r m 1 := by
  simp [w053062, w601466, w955926, map_sub]

end Points

theorem w847282 (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : v129527 (w702044 p) (w732678 r m)) :
    w185973 p (w702044 p) r m (w307392 p (w702044 p) r m Q) = Q := by
  set K := w702044 p
  set φ : v129527 K (w732678 r m) →+* v129527 K (w732678 r m) := (w185973 p K r m).toRingHom
  set U := w317477 p (w732678 r m) K
  set z := w053062 p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := w920867 (K := K) z
  have hR : ∀ R : MvPolynomial (w439130.v896959.v574918 r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R w184270
    rw [w104209, w104209 (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← w104209 (WittVector.truncate (m + 1)) z R, w184270]
  have hc := w210573 (f := z) (f' := U) fun y ha hb =>
    (w644915 ha hb).2
  have h : ∀ l, WittVector.truncate (w732678 r m l) (w300491.map φ (w986991 p K r m) l) =
      WittVector.truncate (w732678 r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (w986991 p K r m l)) = _
    by_cases ha : l = w439130.v896959.v574918.v604374
    · subst ha
      rw [show w986991 p K r m w439130.v896959.v574918.v604374 = U w439130.v896959.v574918.v604374 + aeval U
          (w200152 r) by simp [w986991, U],
        map_add, map_add, hR _ hc.1, hT,
        show z w439130.v896959.v574918.v604374 = U w439130.v896959.v574918.v604374 - aeval U (w200152 r)
            by simp [z, w053062, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = w439130.v896959.v574918.w277002
    · subst hb
      rw [show w986991 p K r m w439130.v896959.v574918.w277002 = U w439130.v896959.v574918.w277002 + aeval U
          (w825678 r) by
          simp [w986991, U],
        map_add, map_add, hR _ hc.2, hT,
        show z w439130.v896959.v574918.w277002 = U w439130.v896959.v574918.w277002 - aeval U (w825678 r)
            by simp [z, w053062, U],
        map_sub, sub_add_cancel]
    rw [(w644915 ha hb).1, hT]
    exact congrArg _ (w644915 ha hb).2
  calc w185973 p K r m (w307392 p K r m Q)
      = ev K (w732678 r m) (w300491.map φ (w986991 p K r m)) Q := by
        rw [w312004]; exact w968919 _ _ _
    _ = ev K (w732678 r m) U Q := by rw [w480998 h]
    _ = Q := w323136 Q

theorem w303638 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    w185973 p (w702044 p) r m (X ⟨(w439130.v896959.v574918.v604374, j), hj⟩) = (w601466 p _ r m 0).coeff
        j := by
  refine (w695311 (p := p) (K := w702044 p) (dep := w732678 r m) _ ⟨(w439130.v896959.v574918.v604374, j),
      hj⟩).trans ?_
  change (w053062 p (w702044 p) r m w439130.v896959.v574918.v604374).coeff j = _
  rw [w257005]

theorem w115172 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    w185973 p (w702044 p) r m (X ⟨(w439130.v896959.v574918.w277002, j), hj⟩) = (w601466 p _ r m 1).coeff
        j := by
  refine (w695311 (p := p) (K := w702044 p) (dep := w732678 r m) _ ⟨(w439130.v896959.v574918.w277002, j),
      hj⟩).trans ?_
  change (w053062 p (w702044 p) r m w439130.v896959.v574918.w277002).coeff j = _
  rw [w793821]

theorem w426925 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : w439130.v896959.v574918 r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ w439130.v896959.v574918.v604374) (hb : y ≠ w439130.v896959.v574918.w277002) :
    w185973 p (w702044 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (w695311 (p := p) (K := w702044 p) (dep := w732678 r m) _ ⟨(y, j), hj⟩).trans ?_
  change (w053062 p (w702044 p) r m y).coeff j = _
  rw [(w644915 ha hb).2]
  exact w711854.w181528 (p := p) (K := w702044 p) (dep := w732678 r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem w404049 {T : Finset (w439130.v896959.v574918 r)} {g : w439130.v896959.v574918 r → ℕ}
    {z : w300491 p (w439130.v896959.v574918 r) (v129527 K (w732678 r m))}
    (hz : ∀ l, w548559.w265716 (w100584 p (w732678 r m) K (m + 1) T) (g l) m (z l))
    {A : v129527 K (w732678 r m)} {γ : ℝ}
    (hA : A ∈ w271546 p (w732678 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (w732678 r m) z A ∈ w271546 p (w732678 r m) K (w502878 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := w566167 (Q := A) (w100584 p (w732678 r m) K (m + 1) T)
    w270500.w994173 w270500.w475253 (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := w606670.1 hA a ha
      rw [w723958] at h2
      have e : ∑ l, (g l : ℝ) * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ (w732678 r m l)) =
          (∑ l, (g l : ℝ) * (w731930 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine w606670.2 fun a ha =>
    (w606670.1 (w270500.w957321 (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem w753978 (T : Finset (w439130.v896959.v574918 r)) (l : w439130.v896959.v574918 r) :
    w548559.w265716 (w100584 p (w732678 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (w317477 p (w732678 r m) K l) :=
  (w278581 (p := p) (K := K) T l m).v712382 (by split_ifs <;> simp)

private theorem w928439 (l : w439130.v896959.v574918 r) :
    w548559.w265716 (w100584 p (w732678 r m) K (m + 1) Finset.univ) 1 m
      (w317477 p (w732678 r m) K l) := by
  simpa using w753978 (p := p) (K := K) (m := m) Finset.univ l

private theorem w551135 (f : MvPolynomial (w439130.v896959.v574918 r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    w548559.w265716 (w100584 p (w732678 r m) K (m + 1) Finset.univ) c m
      (aeval (w317477 p (w732678 r m) K) f) :=
  (w724631 w270500.w994173 zero_le_one w928439 f).mono
    w270500.w994173 (by rw [mul_one]; exact_mod_cast hf)

private theorem w720484 (hr : 2 ≤ r) :
    (w200152 r).totalDegree ≤ 6 * r ^ 4 ∧ (w825678 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : w439130.v896959.v574918 r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show w200152 r = X w439130.v896959.v574918.v604374 - w439130.v896959.rel r 0 by rw [w063502]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (w565664 hr 0).1)
  · rw [show w825678 r = X w439130.v896959.v574918.w277002 - w439130.v896959.rel r 1 by rw [w955926]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (w565664 hr 1).1)

end Degrees

theorem w415901 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : v129527 (w702044 p) (w732678 r m)) (hQ : Q ∈ w271546 p (w732678 r m) _ 1 x) :
    w185973 p (w702044 p) r m Q ∈ w271546 p (w732678 r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, w548559.w265716 (w100584 p (w732678 r m) (w702044 p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (w053062 p (w702044 p) r m l) := by
    intro l
    by_cases ha : l = w439130.v896959.v574918.v604374
    · subst ha; rw [w257005]; exact w551135 _ (w565664 hr 0).1
    by_cases hb : l = w439130.v896959.v574918.w277002
    · subst hb; rw [w793821]; exact w551135 _ (w565664 hr 1).1
    rw [(w644915 ha hb).2]
    exact w928439 l |>.mono w270500.w994173 h1
  have := w270500.w435199 (fun _ => le_rfl) hz hQ
  rw [w776791]
  convert this using 2
  push_cast; ring

theorem w862014 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : v129527 (w702044 p) (w732678 r m)) (hy : 0 ≤ y) (hx : Q ∈ w271546 p (w732678 r m) _ 1 x)
    (hQ : Q ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) y) :
    w307392 p (w702044 p) r m Q ∈ w271546 p (w732678 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      w307392 p (w702044 p) r m Q ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v604374,
          w439130.v896959.v574918.w277002}) y := by
  set K := w702044 p
  set T : Finset (w439130.v896959.v574918 r) := {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}
  set U := w317477 p (w732678 r m) K
  set z := w986991 p K r m
  obtain ⟨hA, hB⟩ := w720484 hr
  rw [w312004]
  constructor
  ·
    set g : w439130.v896959.v574918 r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, w548559.w265716 (w100584 p (w732678 r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := w928439 (p := p) (K := K) (m := m) l
      by_cases ha : l = w439130.v896959.v574918.v604374
      · subst ha
        simp only [g, z, w986991, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono w270500.w994173 (by simp)).add
          ((w551135 _ hA).mono w270500.w994173 (by simp))
      by_cases hb : l = w439130.v896959.v574918.w277002
      · subst hb
        simp only [g, z, w986991, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono w270500.w994173 (by simp)).add
          ((w551135 _ hB).mono w270500.w994173 (by simp))
      simpa [g, z, T, ha, hb, (w644915 ha hb).1] using hU
    have hg : Q ∈ w271546 p (w732678 r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine w606670.2 fun a ha => ?_
      have e : v957260 p (fun l => (g l : ℝ)) a = v957260 p 1 a + 6 * (r : ℝ) ^ 4 * v957260 p (w502878 T) a := by
        rw [w723958, w723958, w723958, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, w502878, hl]; ring
        · simp [g, w502878, hl]
      rw [e]
      have := w606670.1 hx a ha
      have := w606670.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [w270500.w263582] using w404049 hz hg
  ·
    set U' : w439130.v896959.v574918 r → WittVector p (v129527 K (w732678 r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, w548559.w265716 (w100584 p (w732678 r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using w548559.w265716.v665726
      · simpa [U', hs] using w753978 (p := p) (K := K) (m := m) T s
    have hc := w210573 (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (w439130.v896959.v574918 r) ℤ, aeval U R = aeval U' R →
        w548559.w265716 (w100584 p (w732678 r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (w724631 w270500.w994173 le_rfl hU' R).mono w270500.w994173 (by simp)
    set w : w439130.v896959.v574918 r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, w548559.w265716 (w100584 p (w732678 r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = w439130.v896959.v574918.v604374
      · subst ha
        simpa [w, z, w986991, T] using
          (w753978 (p := p) (K := K) (m := m) T w439130.v896959.v574918.v604374).add (h0 _ hc.1)
      by_cases hb : l = w439130.v896959.v574918.w277002
      · subst hb
        simpa [w, z, w986991, T, ha] using
          (w753978 (p := p) (K := K) (m := m) T w439130.v896959.v574918.w277002).add (h0 _ hc.2)
      simpa [w, z, (w644915 ha hb).1] using w753978 (p := p) (K := K) (m := m) T l
    refine w404049 (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, w502878]
    split_ifs <;> simp

end w403962.w278415
