import P.M30497
import P.M93706
import P.M59981
import P.M23272

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private def w359016 : WittVector p (w007973 (w702044 p) D.n α) :=
  w092630 p (w702044 p) (w317477 p (fun _ : α => D.n) (w702044 p)) D.den

private theorem w333856 {Q : w007973 (w702044 p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hle

private theorem w047778 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.w054410]

private theorem w110486 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.w047778, pow_succ, mul_div_mul_right _ _ hp]

private theorem w773445 {j : ℕ} (hj : j < D.n) :
    D.w359016.coeff j ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := w439130.w966260.w279396.w393910 p (w702044 p) D.n (ι := α) 1 hu
  have hK := w439130.w966260.w279396.w526386 p (w702044 p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, w548559.w265716 (w439130.w966260.w279396.w919884 p (w702044 p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (w317477 p (fun _ : α => D.n) (w702044 p) a) :=
    fun a => w439130.w966260.w279396.w097385 p (w702044 p) D.n (fun _ => le_rfl) a hj
  have hD := w439130.w966260.w279396.w522854 p (w702044 p) hm hK zero_le_one huni D.w827875
  have h : D.w359016.coeff j ∈
      w271546 p _ (w702044 p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
              hD j le_rfl
  refine D.w333856 h (le_of_eq ?_)
  push_cast
  ring

private theorem w098989 :
    D.w359016.coeff 0 ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.w333856 (D.w773445 D.w054410) (le_of_eq ?_)
  rw [mul_div_assoc, D.w110486 0, pow_zero, mul_one_div]

private theorem w734656 :
    w092630 p (w702044 p) D.w937253 D.den = WittVector.map (algebraMap _ D.Field) D.w359016 := by
  have w428092 : (WittVector.map (algebraMap (w007973 (w702044 p) D.n α) D.Field)).comp
      (w092630 p (w702044 p) (w317477 p (fun _ : α => D.n) (w702044 p))) = w092630 p (w702044 p) D.w937253 := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
  rw [← w428092]
  rfl

private theorem w827621 : D.w359016.coeff 0 ≠ 0 := by
  intro h
  apply D.w431497
  have w167635 : (D.v779970 ∘ Sum.inl : α → WittVector p D.Field) = D.w937253 := rfl
  rw [w167635, D.w734656, WittVector.map_coeff, h, map_zero]

private theorem w406034 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.w359016.coeff 0 ^ (D.n * p ^ j)) * D.w849071.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.w359016 * D.w849071 = 1 := by
    rw [← D.w734656]
    exact D.w385654
  exact w005240 p (w702044 p) D.n D.N D.w359016 D.w054410 D.w827621
      (fun j hj => D.w773445 hj)
    D.w849071 hE j hj

private def w389865 (e : ℕ) : Submodule (w702044 p) D.Field where
  carrier := {y | ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1
      ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.w359016.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem w937102 {e : ℕ} {y : D.Field} : y ∈ D.w389865 e ↔
    ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.w359016.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem w515417 {e e' : ℕ} (h : e ≤ e') : D.w389865 e ≤ D.w389865 e' := by
  intro y hy
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.w937102.2 ⟨Q * D.w359016.coeff 0 ^ (D.n * k),
    D.w333856 (w294710 hQ (w539713 D.w098989 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, w611094, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem w532109 {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.w389865 e) (hz : z ∈ D.w389865 e') :
    y * z ∈ D.w389865 (e + e') := by
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.w937102.1 hz
  refine D.w937102.2 ⟨Q * Q', D.w333856 (w294710 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, w611094, hQz, mul_add, pow_add]
    ring

private theorem w084494 : (1 : D.Field) ∈ D.w389865 0 := by
  have h := w439130.w966260.w279396.w256534 p (w702044 p) (dep := fun _ : α => D.n) 1 (1 : w702044 p)
  rw [C_1] at h
  exact D.w937102.2 ⟨1, D.w333856 h (le_of_eq (by simp)), by simp⟩

private theorem w165892 {e : ℕ} {y : D.Field} (hy : y ∈ D.w389865 e) (k : ℕ) :
    y ^ k ∈ D.w389865 (k * e) := by
  induction k with
  | zero => simpa using D.w084494
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.w532109 ih hy

private theorem w899253 (a : α) {j : ℕ} (hj : j < D.n) :
    (D.w937253 a).coeff j ∈ D.w389865 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (w317477 p (fun _ : α => D.n) (w702044 p) a).coeff j ∈
      w271546 p (fun _ : α => D.n) (w702044 p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
              (1 * p / (p : ℝ) ^ D.n)) :=
    w439130.w966260.w279396.w097385 p (w702044 p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.w937102.2 ⟨(w317477 p (fun _ : α => D.n) (w702044 p) a).coeff j * D.w359016.coeff 0 ^ (D.n * p ^ j),
    D.w333856 (w294710 hX (w539713 D.w098989 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.w110486 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem w017276 {j : ℕ} (hj : j < D.n) : D.w849071.coeff j ∈ D.w389865 (p ^ j) := by
  obtain ⟨B, hB, w550553⟩ := D.w406034 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.w937102.2 ⟨B, D.w333856 hB ?_, by rw [← w550553, map_pow]⟩
  rw [mul_div_assoc, D.w110486 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem w372997 (v : v973332 fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.w849071 D.w937253) v.1.1).coeff v.1.2 ∈ D.w389865
        (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.w017276 hj
  | some a => exact D.w899253 a hj

private theorem w072344 (m : v174850 fun _ : Option α => D.n) :
    ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) (monomial m (1 : w702044 p)) ∈
      D.w389865 (Finsupp.weight (fun v : v973332 (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.w084494
  · intro f g hf hg
    rw [← mul_one (1 : w702044 p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.w532109 hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) (X v) =
        ((fun o : Option α => o.elim D.w849071 D.w937253) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.w165892 (D.w372997 v) k

private theorem w862867 (m : v174850 fun _ : Option α => D.n) :
    v957260 p 1 m = (Finsupp.weight (fun v : v973332 (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
            (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [v957260]
  · intro f g hf hg
    rw [v957260, map_add, ← v957260, ← v957260, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [v957260, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, w269440,
      Nat.cast_mul, Nat.cast_pow, D.w110486 v.1.2]
    ring

theorem w125096 {b : ℕ} {y : D.Field} (hy : y ∈ D.v814383 b) :
    ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ (D.n * b) * y := by
  obtain ⟨F, hF, w298432⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at w298432
  subst w298432
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (w702044 p) _ (fun o : Option α => o.elim D.w849071 D.w937253) F ∈ D.w389865
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : w702044 p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.w515417 ?_ (D.w072344 m))
    have h1 := w606670.1 hF m hm
    rw [D.w862867 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, w611094⟩ := D.w937102.1 hmem
  refine ⟨Q, D.w333856 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [w611094, show D.w691975 = D.w359016.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end v999155
end w439130.w078010.w044297

end

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

private abbrev w083519 : Option α → WittVector p D.Field := fun o => o.elim D.w849071 D.w937253

private theorem v735193 (b : ℝ) : D.v814383 b = w714333 p (w702044 p) D.n (w083519 D) b := rfl

theorem v199028 {a b : ℝ} (h : a ≤ b) : D.v814383 a ≤ D.v814383 b :=
  (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).1 h

theorem w913935 : (1 : D.Field) ∈ D.v814383 0 :=
  (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).2.1

theorem w775845 (a b : ℝ) : D.v814383 a * D.v814383 b ≤ D.v814383 (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).2.2.1 a
      b y z hy hz

section w130144
open w439130.V.v748001 (w130144)
variable {η S : Type} [CommRing S] [Algebra (w702044 p) S] {x : η → WittVector p S}

private theorem w205470 {c c' : ℝ} {a : WittVector p S} (h : w130144 p (w702044 p) D.n x c a)
    (hc : c ≤ c') :
    w130144 p (w702044 p) D.n x c' a := fun j hj =>
  (D.w953084 p (w702044 p) D.n η S x).1 (by gcongr) (h j hj)

private theorem w545328 (w : WittVector p (w702044 p)) :
    w130144 p (w702044 p) D.n x 0 (WittVector.map (algebraMap (w702044 p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.w953084 p (w702044 p) D.n η S x).2.1

private theorem w174894 {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, w130144 p (w702044 p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : w130144 p (w702044 p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.w953084 p (w702044 p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem w041916 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, w130144 p (w702044 p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (v608917 p))
    (hP : P.totalDegree ≤ M) :
    w130144 p (w702044 p) D.n x M (w092630 p (w702044 p) y P) := by
  have L := D.w953084 p (w702044 p) D.n η S x
  rw [w092630, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (w130144 p (w702044 p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (w205470 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have w795580 : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast w545328 D (P.coeff d))
      (w174894 D y hy d Finset.univ)
  exact w205470 D this (by exact_mod_cast (zero_add _).le.trans w795580)

end w130144

open w439130.V.v748001 (w130144) in
theorem w688276 {b : ℕ} {A : w007973 (w702044 p) D.n (α ⊕ β)} (hA : A ∈ w271546 p _ (w702044 p) 1 b) :
    D.w032541 A ∈ D.v814383 ((D.N + 1) * b : ℕ) := by
  have L := D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)
  have w559697 : ∀ a, w130144 p (w702044 p) D.n (w083519 D) 1 (D.w937253 a) := fun a => L.2.2.2.1 (some a)
  have w167635 : ∀ l, w130144 p (w702044 p) D.n (w083519 D) (D.N + 1 : ℕ) (D.v779970 l) := by
    rintro (a | l)
    · exact w205470 D (w559697 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (w041916 D D.w937253 w559697 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.v779970 (D.N + 1) b w167635 (Submodule.mem_map_of_mem hA)
  rw [v735193, Nat.cast_mul]
  exact h

open w439130.V.v748001 (w130144) in
theorem w080048 : D.v064536 ≤ D.v814383 (D.N * D.k : ℕ) := by
  have L := D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)
  have hr : ∀ i, w130144 p (w702044 p) D.n (w083519 D) D.N (w092630 p (w702044 p) D.w937253 (D.ρ i)) :=
      fun i =>
    w041916 D D.w937253 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.w462804 i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [v735193]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem w968919 {ι S S' : Type} [CommRing S] [Algebra (w702044 p) S] [CommRing S']
    [Algebra (w702044 p) S']
    (f : S →ₐ[w702044 p] S') (z : w300491 p ι S) (Q : w007973 (w702044 p) D.n ι) :
    f (ev (w702044 p) _ z Q) = ev (w702044 p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem w656950 {σ S S' : Type} [CommRing S] [Algebra (w702044 p) S] [CommRing S']
    [Algebra (w702044 p) S']
    (f : S →ₐ[w702044 p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (v608917 p)) :
    WittVector.map f.toRingHom (w092630 p (w702044 p) z P) =
      w092630 p (w702044 p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open w439130.V.v748001 (w130144) in
theorem w131308 {y : D.Field} (hy : y ∈ D.v064536) (hk : D.k ≤ D.k') :
    ∃ Z : w007973 (w702044 p) D.n α, Z ∈ w271546 p _ (w702044 p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.w799342 Z ∈ D.w175660 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : w300491 p κ (w007973 (w702044 p) D.n α) := fun i => w092630 p (w702044 p) (w317477 p _ (w702044 p)) (D.ρ i) with hr
  refine ⟨ev (w702044 p) _ r G, ?_, ?_, ?_⟩
  · have L := D.w953084 p (w702044 p) D.n α (w007973 (w702044 p) D.n α) (w317477 p _ (w702044 p))
    have w660186 : ∀ i, w130144 p (w702044 p) D.n (w317477 p _ (w702044 p)) D.N (r i) := fun i =>
      w041916 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.w462804 i)
    obtain ⟨Z, w512847, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k w660186 (Submodule.mem_map_of_mem hG.2)
    have w681963 : ev (w702044 p) _ r G = Z := by simpa [w323136] using he.symm
    rw [w681963, Nat.cast_mul]
    exact w512847
  · have h := w968919 D (IsScalarTower.toAlgHom (w702044 p) (w007973 (w702044 p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (w702044 p) _ _ G = ev (w702044 p) _ (fun i => w092630 p (w702044 p) D.w937253 (D.ρ i)) G
    congr 2
    funext i
    exact w656950 _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have w376249 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have w214820 : ∀ i, w439130.w966260.Core.w647678 D.n (WittVector.map
        (pull p (w702044 p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.v919740 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, v919740, w902689, w092630, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact w439130.V.v801307.w468141.w003238 D.n _ id (D.ρ i)
    have h := (D.w572395 _ hinj).2.2.2.2 _ r D.v919740 D.k w376249 w214820
    exact w439130.w966260.w249689.w304678 hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end v999155
end w439130.w078010.w044297

end
