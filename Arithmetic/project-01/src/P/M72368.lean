import P.M97798
import P.M43479
import P.M01897
import P.M40629
import P.M21865
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w858682.w200878
open MvPolynomial Sum w456828 w456828.C w456828.C.w193593 w439130.V.w618655 w439130.v734797
open E291425 (w687479)
open w955610 (v818239 w148100 w956927 w980487 w663510)
open Fintype (card)
attribute [local irreducible] w456828.w731930
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem v122109 {P : w386578 (Option γ)} {c : γ → w687479} (l : card γ ≤ g) (w237790 : w108942 g P) (H1 : 1 ≤ H) (hc : ∀ j, v818239 ![1, c j] ≤ H) {a : w687479}
    (h : P w687479 fun o => o.elim a c) : ∃ b, v818239 ![1, b] ≤ (T 6 g : ℕ) * H ∧ P w687479 fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra w687479 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap w687479 Ω (c j)) → IsAlgebraic w687479 a
  · obtain ⟨S, -, s1, s2⟩ := v939934 γ g P c H l w237790 H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, w066881, w894543⟩ := gen w237790 c tr
  obtain ⟨m, w258653⟩ := w816339.w079519 (L := w687479) w066881 (w816339.w592832.trans m1.1)
  have u : w429958 g g + 1 ≤ T 6 g := w560616 5 0 ((w125260 (Le.v570375 (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (w765902 0 _)))).add Le.v952775)
  exact ⟨_, (w560014 m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (w894543 w687479 _ w258653).2 p⟩
theorem w352798 {P : w386578 (γ ⊕ ι)} {c : γ → w687479} (l : card γ + card ι ≤ g) (w237790 : w108942 g P) (H1 : 1 ≤ H) (hc : ∀ j, v818239 ![1, c j] ≤ H)
    {x : ι → w687479} (w322294 : P w687479 (Sum.elim c x)) : ∃ y, P w687479 (Sum.elim c y) ∧ ∀ i, v818239 ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := w560616 10 0 ((((Le.v570375 (j := 0) (w433651 0 g)).add (.v570375 (w433651 0 g))).T 6).pow (.v570375 (w433651 0 g)))
  have w747348 : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (w896229 6 _)
  generalize hB : T 6 (g + g) = B at b w747348
  have w971503 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 w747348
  have k : ∀ J : Finset ι, ∃ v u : ι → w687479, (∀ j, v818239 ![1, v j] ≤ B ^ J.card * H) ∧
      P w687479 (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (w560014 0).trans (by simpa using H1), by simpa using w322294⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ w971503)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := v122109 (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (w309973.mono (show g + card ι ≤ g + g by omega) (w309973.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (w309973.ex (w309973.w876644 (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) w237790)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P w687479 (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P w687479 (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) w971503)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right w747348 (by rw [Finset.card_univ]; omega)).trans b
theorem w479638 {v : α → w687479} (h : v818239 v ≤ H) : ∃ s : w687479, s ≠ 0 ∧ ∀ i, v818239 ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, w337339.S] using w337339.S.v665726 (H := H)) ((w663510 v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg v818239 (_root_.funext fun k => ?_)))
    ((w337339.v121055 ((v m)⁻¹ • v) ![m, i]).trans ((w148100 v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def w886607 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (w465394 a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem w027683 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t → R) (k) :
    aeval z (w886607 a₀ (X : _ → MvPolynomial _ ℤ) k) = w886607 a₀ z k := by
  rcases k with k | k <;> simp only [w886607, elim_inl, elim_inr, w683480, w800006, Function.comp_def, aeval_X]
theorem w364621 (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem w056017 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    v992012 (4 * (n ^ n + (n + 2) * (n + 2))) (w886607 (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, v992012 g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [w180293 g.zero_le w313180, w384365]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t) j, v992012 (n + 2) (w916375 a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    w180293 (by omega) (w863732 fun l => w528888 (w727740 _) (w727740 _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t) v, d ≤ n → (∀ j, v992012 (n + 2) (v j)) →
      v992012 (n ^ n + (n + 2) * (n + 2)) (v489123 (fun ω => X (c ω)) v) := fun {d} c v l w573381 =>
    w180293 (by have := w364621 h l n0; rw [Fintype.card_fin]; nlinarith) (w863732 fun ω => w528888 (w727740 _) (w863732 fun k => w573381 _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact w180293 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (w670820 (w863732 fun p => w528888 (w727740 _) (w727740 _)).1 (i _ _))
  · exact w180293 (by nlinarith) (w670820 (w863732 fun p => w528888 (w727740 _) (w727740 _)).1 (i _ _))
  · exact w180293 (by nlinarith) (w670820 (w528888 (w727740 _) (u _ _ _)) (w528888 (w727740 _) (u _ _ _)))
  · exact w180293 (by nlinarith) (w670820 (w528888 (w _ _ hd (u _ _)) (u _ _ _)) (w528888 (w _ _ hd (u _ _)) (u _ _ _)))
  · exact w180293 (by nlinarith) (w670820 (g := 3 * (N + (n + 2) * (n + 2))) (w180293 (by nlinarith) (w590029 (u _ _ _) _))
      (w180293 (by nlinarith) (w863732 fun j => w528888 (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem v596482 : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .v570375 ((Nat.add_le_add_left (by omega) n).trans (w765902 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.v570375 (j := 0) (w433651 0 n)).pow (.v570375 (w433651 0 n))
  exact ⟨w560616 4 0 ((Le.v952775 (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    w560616 5 0 ((Le.v952775 (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem w079641 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (w265173 ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ v596482.2
  have a := w364621 h hd n0
  have b := w364621 h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem w868107 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    w108942 (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ w265173 ι α β δ t → Ω) => ∀ k, w886607 a₀ z k = 0 := by
  classical
  refine w309973.iff (fun Ω _ z => ?_) (w873941 (R := Finset.univ.image (w886607 a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, w027683]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact w180293 v596482.1 (w056017 a₀ h ha hb hd ht n0 k)
theorem w606811 {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : w265173 ι α β δ t → R) :
    (∀ k, w886607 a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, w465394 a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem w750059 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → w687479} {q q' : σ → β → w687479} (hp : ∀ s, v818239 (p s) ≤ H) (hq : ∀ s, v818239 (q s) ≤ H) (hq' : ∀ s, v818239 (q' s) ≤ H)
    {y : w265173 ι α β δ t → w687479} (e0 : ∀ k, w465394 a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : w265173 ι α β δ t → w687479,
      (∀ k, w465394 a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, v818239 ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => w479638 (hp s)
  choose b w277002 w747348 using fun s => w479638 (hq s)
  choose c c0 c1 using fun s => w479638 (hq' s)
  have w := w606811 (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, w617143, w020316⟩ := w352798 (w079641 h ha hb hd ht hs n0) (w868107 a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, w747348 s i, c1 s i]) ((w y).2 ⟨e0, fun s k => w772268 a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 w617143).1, fun s k => ?_, fun i => (w020316 i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (w938509 (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := w772268 a₀ z (((w z).1 w617143).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (w277002 s), inv_smul_smul₀ (c0 s)] at this

theorem v306299 (u : ι → w687479) : v818239 (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * v818239 u := by
  induction d with
  | zero => simpa using (w980487 (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := w816299.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := w337339.v121055 u fun ω : Fin (d + 1) → ι => ω 0
    have b := w337339.v121055 (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem v791119 {y : w265173 ι α β δ t → w687479} {m : ℕ} (hy : ∀ i, v818239 ![1, y i] ≤ m * H) {u v : ι → w687479}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, v387176 y u i j * v j) :
    δ * v818239 u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + v818239 v := by
  have a := w816299.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := w816299.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := w337339.v121055 (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := w337339.v121055 v (Prod.fst : ι × (Fin t → ι) → _)
  have f := v306299 (d := t) u
  have k := w337339.v821038 (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := w956927 u (t + δ)
  simp only [h, v387176, v489123, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem w059429 {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end w858682.w200878
