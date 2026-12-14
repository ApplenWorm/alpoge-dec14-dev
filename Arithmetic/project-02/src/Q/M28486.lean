module
public import Q.M97701
public import Q.M54411

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace w557959
def w844877 (k : Type*) [Field k] (n m : ℕ) : w560912 (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem w508615 {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (w844877 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem w528004 (m : ℕ) : Monotone (w844877 k n m).F := fun _ _ _ => le_rfl

theorem w597337 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (w844877 k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem w556221 {m : ℕ} {v : V n} (w573381 : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (w844877 k n m).F x :=
  w508615.2 (X_mem_supported.2 w573381)

theorem w031479 (m : ℕ) (i : Fin n) :
    w265716 (w844877 k n m) 0 m (w261492 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [w261492, WittVector.coeff_mk, h, if_true]
    exact (w844877 k n m).one |> fun h1 => by simpa using h1
  · simp only [w261492, WittVector.coeff_mk, h, if_false]
    exact w556221 hj _

theorem w572376 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    w265716 (w844877 k n m) 0 m (w667821 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : w265716 (w844877 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    w265716.w742607 (w556221 (Nat.zero_le m) 0)
  have h2 := w265716.pow (w031479 (p := p) (k := k) m i0) (e i)
  have h3 : w265716 (w844877 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else w261492 p fun j => X (i, j)) := by
    split_ifs
    · exact w265716.v122109
    · exact w031479 m i
  have := w265716.mul (w265716.mul h1 h2) h3
  simpa [w667821] using this

end w557959

open w557959 in
theorem w548073 {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (v089970 B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, w265716 (w844877 k n m) 0 m (z i) := fun i j hj => w508615.2 (hz i j hj)
  have hact := fun i => w265716.v089970 (w597337 m) B hz' i
  have : ev k (v089970 B z) P ∈ (w844877 k n m).F 0 := by
    refine w560912.w380315 (w844877 k n m) (w528004 m) (w597337 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v w573381
      have w291978 : v.2 ≤ m := (mem_supported.1 hP) w573381
      exact w508615.2 (w508615.1 (hact v.1 v.2 w291978))
    · intro a _; simp [Finsupp.weight_apply]
  exact w508615.1 this

theorem w841167 (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (w317477 p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open w557959 in
theorem w578063 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (w667821 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  w508615.1 (w572376 m e i0 i j hj)

namespace w557959
variable {s : ℕ}

theorem w715886 (Φ : w560912 (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, w790130 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : w821299 (w544706 p) s P) :
    ev k (v089970 B z) P ∈ Φ.F s := by
  refine w560912.w380315 Φ hm hk (fun v => (w544706 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := w790130.v089970 hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [w544706]; push_cast; ring
  · intro a ha
    rw [w891024 (w := w544706 p)]
    exact_mod_cast hP a ha

theorem w585280 (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (w178168 k u).F 0 := by
  rw [algebraMap_eq]; exact w789809 u c

theorem w964158 (m : ℕ) (i : Fin n) :
    w790130 (w178168 k fun v : V n => (w246166 p v : ℤ)) 0 m
      (w261492 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [w261492, WittVector.coeff_mk, if_true]
    simpa using (w178168 k fun v : V n => (w246166 p v : ℤ)).one
  · simp only [w261492, WittVector.coeff_mk, h, if_false]
    convert w901833 (R := k) (fun v : V n => (w246166 p v : ℤ)) (i, j) using 2
    simp [w246166, h]

theorem w756002 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    w790130 (w178168 k fun v : V n => (w246166 p v : ℤ)) 1 m
      (w667821 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := w957124 (R := k) fun v : V n => (w246166 p v : ℤ)
  have h1 : w790130 (w178168 k fun v : V n => (w246166 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine w265716.toR hm (w265716.w742607 ?_)
    convert w901833 (R := k) (fun v : V n => (w246166 p v : ℤ)) (i, 0) using 2
    simp [w246166]
  have h2 := w790130.pow hm (w964158 (p := p) (k := k) m i0) (e i)
  have h3 : w790130 (w178168 k fun v : V n => (w246166 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else w261492 p fun j => X (i, j)) := by
    split_ifs
    · exact w265716.toR hm w265716.v122109
    · exact w964158 m i
  have := w790130.mul hm (w790130.mul hm h1 h2) h3
  simpa [w667821] using this

theorem w191354 (m : ℕ) (i w674330 : Fin n) :
    w265716 (w178168 k fun v : V n => -(w579066 i v : ℤ)) 0 m
      (w261492 p fun j => (X (w674330, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [w261492, WittVector.coeff_mk, if_true]
    simpa using (w178168 k fun v : V n => -(w579066 i v : ℤ)).one
  · simp only [w261492, WittVector.coeff_mk, h, if_false]
    convert w901833 (R := k) (fun v : V n => -(w579066 i v : ℤ)) (w674330, j) using 2
    simp [w579066, h]

theorem w443048 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    w265716 (w178168 k fun v : V n => -(w579066 i v : ℤ)) (if i' = i then -1 else 0) m
      (w667821 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : w265716 (w178168 k fun v : V n => -(w579066 i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine w265716.w742607 ?_
    convert w901833 (R := k) (fun v : V n => -(w579066 i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [w579066, h]
  have h2 := w265716.pow (w191354 (p := p) (k := k) m i i0) (e i')
  have h3 : w265716 (w178168 k fun v : V n => -(w579066 i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else w261492 p fun j => X (i', j)) := by
    split_ifs
    · exact w265716.v122109
    · exact w191354 m i i'
  have := w265716.mul (w265716.mul h1 h2) h3
  simpa [w667821] using this

end w557959

open w557959 in
theorem w287211 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : w821299 (w544706 p) s P) : w821299 (w544706 p) s (ev k (v089970 B (w317477 p k)) P) := by
  have hz : ∀ i m, w790130 (w178168 k fun v : V n => (w544706 p v : ℤ)) 1 m (w317477 p k i) := by
    intro i m j _
    simp only [w317477, WittVector.coeff_mk]
    convert w901833 (R := k) (fun v : V n => (w544706 p v : ℤ)) (i, j) using 2
    simp only [w544706]; push_cast; ring
  exact w335715.1 (w715886 _ (w957124 _) (w585280 _) B _ hz hP)

open w557959 in
theorem w839638 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : w821299 (w544706 p) s P) :
    w821299 (w246166 p) s (ev k (v089970 B (w667821 p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  w335715.1 (w715886 _ (w957124 _) (w585280 _) B _
    (fun i m => w756002 m e i0 i) hP)

open w557959 in
theorem w845383 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : w423888 (w587820 p i) μ (ev k (v089970 B (w317477 p k)) P)) :
    w423888 (w579066 i) μ (ev k (v089970 B (w667821 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := w667821 p e i0 (X : V n → MvPolynomial (V n) k) with w080598
  have heq : ev k (v089970 B z) P = ev k z (ev k (v089970 B (w317477 p k)) P) := by
    rw [w968919]; simp only [v252849, w732962]
  rw [heq]
  refine w978790.1 ?_
  refine w560912.w380315 _ (w957124 _) (w585280 _) (fun v => -(w587820 p i v : ℤ)) _ (-μ) _ ?_
    (w731466.1 (w978790.2 hP))
  intro v _
  have := w443048 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [w587820, h]

end w548559
