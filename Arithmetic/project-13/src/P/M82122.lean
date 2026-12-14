import P.M48061
import P.M84070

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.w966260.v542217
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012)
open w357961.w080701 (w702044)
open Fintype (card)
open w439130.w906888

namespace w398868

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem w796526 (hL : v748001.w800262) {c c' : ℝ} {a : WittVector p S}
    (h : v748001.w130144 p K n x c a)
    (hc : c ≤ c') : v748001.w130144 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem w138514 (hL : v748001.w800262) {c c' : ℕ} {a : WittVector p S}
    (h : v748001.w130144 p K n x c a)
    (hc : c ≤ c') : v748001.w130144 p K n x c' a :=
  w796526 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem w390933 (c : ℝ) : v748001.w130144 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem w421746 (w : WittVector p K) (c : ℕ) :
    v748001.w130144 p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine v748001.w251555 p K n x ?_ (v748001.w386298 p K n x _)
  positivity

theorem w364706 (hL : v748001.w800262) (l : η) : v748001.w130144 p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem w975627 (hL : v748001.w800262) (c : ℕ) (m : ℤ) :
    v748001.w130144 p K n x c (m : WittVector p S) :=
  w796526 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem w169499 (hL : v748001.w800262) {c : ℕ} {a b : WittVector p S}
    (ha : v748001.w130144 p K n x c a)
    (hb : v748001.w130144 p K n x c b) : v748001.w130144 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem w385127 (hL : v748001.w800262) {c c' : ℕ} {a b : WittVector p S}
    (ha : v748001.w130144 p K n x c a)
    (hb : v748001.w130144 p K n x c' b) : v748001.w130144 p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem w718207 (hL : v748001.w800262) {c : ℕ} {a : WittVector p S}
    (ha : v748001.w130144 p K n x c a) (m : ℕ) :
    v748001.w130144 p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

theorem w475776 (hL : v748001.w800262) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, v748001.w130144 p K n x c (f i)) : v748001.w130144 p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w390933 (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w169499 hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w174894 (hL : v748001.w800262) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, v748001.w130144 p K n x c (f i)) :
        v748001.w130144 p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w975627 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine w138514 hL (w385127 hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem w549831 (hL : v748001.w800262) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (w573381 : ∀ i, v748001.w130144 p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    v748001.w130144 p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine w475776 hL _ _ fun d hd => ?_
  have w728137 : ∀ s : Finset α,
      v748001.w130144 p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w975627 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact w138514 hL (w385127 hL (w718207 hL (w573381 i) (d i)) ih) (le_of_eq (by ring))
  have w795580 : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine w138514 hL (w385127 hL (w975627 hL 0 (f.coeff d)) (w728137 d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T w795580

theorem w995686 (hL : v748001.w800262) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, v748001.w130144 p K n x T (c i)) (hz : ∀ i, v748001.w130144 p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        v748001.w130144 p K n x ((g * T : ℕ) : ℝ) (w021680 c z f) :=
  w549831 hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem w171950 (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : v748001.w130144 p K n x c a) :
    a.coeff 0 ∈ v748001.w714333 p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem w713358 {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ v748001.w714333 p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ v748001.w714333 p K n x (D * q) := by
  refine v748001.w421733 p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem w029034 {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (w021680 c z f).coeff 0 = w021680 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (w021680 c z) =
      w021680 (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [w021680]) fun i => by cases i <;> simp [w021680]
  exact DFunLike.congr_fun h f

theorem w509420 {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have w060250 : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), w060250.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (w060250.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end w398868

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open w398868 in
theorem w151050 (hL : v748001.w800262) (𝒜 : w712604 γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, w807485 (𝒜.v738330 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.v074912 g)
    (hb : ∀ j, v992012 g (den j) ∧ v992012 g (cof j) ∧ ∀ l, v992012 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → v608917 p) (c : γ → v608917 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (w702044 p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : w092630 p (w702044 p) X
        (specialize c' (∏ j, rename (v710062 j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (w702044 p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (w873567 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ w021680 cS t 𝒜.D * w873567 = 1 ∧
      u * (WittVector.map (algebraMap (w702044 p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) w873567 ∧
          v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (w021680 cS t 𝒜.D) ∧
      (∀ j f, v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (w021680 cS t (𝒜.β j f))) ∧
      (∀ j f i, v748001.w130144 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (w021680 cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ v748001.w714333 p (w702044 p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (w021680 cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with w603913
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with w575850
  obtain ⟨w155863, w721799⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (w702044 p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w269815, w404303⟩ : ∃ f : μ → v810589 ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, w269815 j (.inl none) = X (.inl none) := fun j => by rw [w404303]; rfl
  have hxs : ∀ j l, w269815 j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [w404303]; rfl
  have w234599 : ∀ a, w155863 (some a) = w155863 none * cS a := fun a => by rw [w721799, w721799, hc a, map_mul]
  have w728137 : (∏ j, w021680 w155863 (w269815 j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [w439130.V.v801307.w914032.w830735, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [w021680, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [w721799, w404303, v710062]
  obtain ⟨w391661, w279690⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, w021680 w155863 (w269815 j') (den j') := ⟨_, fun _ => rfl⟩
  have w074646 : ∀ j, w021680 w155863 (w269815 j) (den j) * w391661 j = 1 := fun j => by
    rw [w279690]
    refine Eq.trans ?_ w728137
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (w021680 w155863 (w269815 j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (w074646 j).symm⟩
  obtain ⟨w271445⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP w271445) (WittVector p S) w155863 (w269815 w271445)).1 (hdu w271445)
  rw [hx0] at hxu
  obtain ⟨w899098, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, w467053⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * w899098 :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [w467053, mul_left_comm, hix, mul_one]
  have w432456 : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      w930919 c t 0 (𝒜.v738330 j).W = 0 := by
    intros; simp [w712604.v738330, w930919]
  have w877461 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : v810589 ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (w021680 c' x (den j)) → IsUnit (w021680 c t 𝒜.D) ∧ ∀ f,
          IsUnit (w021680 c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (w432456 R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [w712604.v738330, w930919] using h1.2.2.2.1 f
  have hxj : ∀ j l, w269815 j (.inl (some l)) = w269815 j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have w575570 : IsUnit (w021680 cS t 𝒜.D) := (w877461 w271445 _ w155863 cS (w269815 w271445) t w234599 (hxj w271445) (hdu w271445)).1
  obtain ⟨w873567, w193190⟩ := w575570.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (w155863 none).coeff 0 = 0
    rw [w721799, WittVector.map_coeff, h0, map_zero]
  obtain ⟨w912599, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have w485009 : w155863 none * WittVector.map (algebraMap (w702044 p) S) w912599 = 1 := by
    rw [w721799, ← map_mul, hic, map_one]
  have w356625 : ∀ v, v748001.w130144 p (w702044 p) n y ((1 : ℕ) : ℝ) (X v) := fun v => w364706 hL (some v)
  have w695223 : v748001.w130144 p (w702044 p) n y ((1 : ℕ) : ℝ) E := w364706 hL none
  have w017581 : ∀ j, v748001.w130144 p (w702044 p) n y (B : ℝ) (w391661 j) := fun j => by
    rw [w279690]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        v748001.w130144 p (w702044 p) n y ((g * 1 : ℕ) : ℝ) (w021680 w155863 (w269815 j') (den j')) :=
      fun j' _ => w995686 hL w155863 (w269815 j') (fun o => by rw [w721799]; exact w421746 _ 1)
        (fun w => by rw [w404303]; exact w356625 _) (den j') (hb j').1.1
    refine w138514 hL (w385127 hL w695223 (w174894 hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), v992012 g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : v810589 ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (w021680 c' x (den j)) → IsUnit (w021680 c t P)) →
      w899098.coeff 0 ∈ v748001.w714333 p (w702044 p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ v748001.w714333 p (w702044 p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (w021680 cS t P).coeff 0 * b = 1 := by
    intro j P hPb w577635
    obtain ⟨v, w, m, w573381, hw, hm, hS⟩ := w897548 (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) w577635 (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨w698452, hxb⟩ : ∃ f : v810589 ι φ → S, ∀ w, f w = (w269815 j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : w021680 (fun o => algebraMap (w702044 p) S ((c' o).coeff 0)) w698452 (den j) *
        (w391661 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (w074646 j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, w029034] at h1
      have w697155 : (fun i => (w155863 i).coeff 0) = fun o => algebraMap (w702044 p) S ((c' o).coeff 0) :=
        funext fun o => by rw [w721799, WittVector.map_coeff]
      have w291390 : (fun i => (w269815 j i).coeff 0) = w698452 := funext fun w => (hxb w).symm
      rw [w697155, w291390] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S w698452 ((w391661 j).coeff 0) hden
    have w465205 : w698452 (.inl none) * w899098.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : w899098.coeff 0 = aeval w698452 v * (w391661 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (w465205.trans h0.symm)
    have w776975 : ∀ w, w698452 w ∈ v748001.w714333 p (w702044 p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, w404303]; exact w171950 hn (w356625 _)
    have w094685 : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have w944894 : (w391661 j).coeff 0 ∈ v748001.w714333 p (w702044 p) n y ((B : ℝ) * q) :=
        w171950 hn (w017581 j)
    have w651042 := w713358 w698452 w094685 w776975 v w573381
    constructor
    · rw [heq]
      refine v748001.w251555 p (w702044 p) n y (le_of_eq ?_)
          (v748001.w346921 p (w702044 p) n y w651042 w944894)
      push_cast; ring
    · refine ⟨aeval w698452 w * (w391661 j).coeff 0 ^ m, ?_, ?_⟩
      · have w945463 := w713358 w698452 w094685 w776975 w hw
        have hem := v748001.w115614 p (w702044 p) n y w944894 m
        refine v748001.w251555 p (w702044 p) n y ?_ (v748001.w346921 p (w702044 p) n y w945463 hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have w407423 : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' w407423
        push_cast at this ⊢
        nlinarith
      · have w846707 : (fun l => (t l).coeff 0) = fun l =>
            w698452 (.inl (some l)) * (aeval w698452 v * (w391661 j).coeff 0) := by
          funext l
          rw [w467053, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have w702422 : (fun i => (cS i).coeff 0) = fun a => algebraMap (w702044 p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [w029034, w846707, w702422]
        exact h1
  obtain ⟨w931836, -⟩ := key w271445 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (w877461 w271445 R c' c x t hc hx h).1
  have w174622 : v748001.w130144 p (w702044 p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) w899098 :=
    w095883 hL y (c := 1) (c₀ := g + B) (w356625 (.inl none))
        (by rw [mul_div_assoc]; exact w931836) hix
  have htS : ∀ l, v748001.w130144 p (w702044 p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [w467053]; exact w385127 hL (w356625 _) w174622
  have w483853 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      v748001.w130144 p (w702044 p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (w021680 cS t P) :=
          fun P hP =>
    w995686 hL cS t (fun a => w421746 (c a) _) htS P hP
  obtain ⟨-, w044916, w619306, w217548⟩ := key w271445 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (w877461 w271445 R c' c x t hc hx h).1
  have w611253 : w873567.coeff 0 = w044916 := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) w193190
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one w217548) (h2.trans w217548.symm)
  have w530360 := w095883 hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (w483853 𝒜.D hsize.1.1) (by rw [mul_div_assoc, w611253]; exact w619306) w193190
  have w162088 := w509420 hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [w603913, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, w873567, (WittVector.map (algebraMap (w702044 p) S) w912599 * w899098) ^ g, ht, w193190, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (w702044 p) S) w912599 * w899098 * (w155863 none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (w702044 p) S) w912599 * w899098 * (w155863 none * X (.inl none)) =
        (w155863 none * WittVector.map (algebraMap (w702044 p) S) w912599) * (X (.inl none) * w899098) by
          ring, w485009, hix, one_mul]
    rw [← mul_pow, ← w721799, h3, one_pow]
  · exact w138514 hL (htS l) w162088.1
  · exact w138514 hL w530360 w162088.2.2.1
  · refine w138514 hL (w718207 hL (w385127 hL (w421746 w912599 0) w174622) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans w162088.2.1
  · exact w138514 hL (w483853 𝒜.D hsize.1.1) w162088.2.1
  · exact w138514 hL (w483853 _ (hsize.2.2.1 j f).1) w162088.2.1
  · exact w138514 hL (w483853 _ (hsize.2.1 j f i).1) w162088.2.1
  · obtain ⟨-, b, w418262, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (w877461 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine v748001.w251555 p (w702044 p) n y ?_ (v748001.w115614 p (w702044 p) n y w418262 (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 w162088.2.2.2

end w439130.w078010
