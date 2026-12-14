module

public import P.M54139
import P.M04920

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem w360647 (hs : 0 ≤ s) (t : v879065 B) (u : v879065 A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : w844658 (v796793 s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((v796793 s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [v796793, dist_eq_norm] using ht l
    · simpa [v796793, dist_eq_norm] using hu l
  have h2 : w844658 (Sum.elim (fun _ : t.L => (!₂[0, s] : v297605)) fun _ : u.L => (0 : v297605)) ≤ w844658 ![(!₂[0,
      s] : v297605), 0] :=
    w451163 _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [w646768, dist_comm, w142066.w325771 hs] at h2
  have h1 : w844658 (v796793 s t u k).y ≤
      w844658 (Sum.elim (fun _ : t.L => (!₂[0, s] : v297605)) fun _ : u.L => (0 : v297605)) + Real.pi * R :=
    w013001 _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem v879065.w228656 {a : ι → v879065 A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(w683382 a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [v879065.w683382] using hR
  · exact h i l

variable (b : κ → v879065 A) (a : ι → v879065 A)

theorem w549878 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (w482381 s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (w482381 s b a fun _ _ => 1).T z := by
  simp only [w482381, w930260.up, v796793, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [v879065.w503394 (z := fun l => z (.inr l)) ha]; ring
  · rw [v879065.w503394 (z := fun l => z (.inl l)) hb]; ring

theorem w936301 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (w482381 s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (w482381 s b a fun _ _ => 1).T z = T z) :
    w482381 s b a m' = (w482381 s b a m).w488279 T := by
  have e : w482381 s b a m' = (w482381 s b a m).w488279 (w482381 s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (w549878 b a s m' z).trans (h z)

theorem w989193 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (w482381 s b a m).v764731 z =
    (v879065.w683382 b).v764731 (fun l => z (.inl l)) + (v879065.w683382 a).v764731 (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (w930260.w240276 _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (w008458 _ _ _ _ z)).trans (by ring))

theorem w969795 : (w482381 s b a 0).ex F G = 0 := by
  exact w930260.w045268 F G (funext fun z => by rw [w549878]; exact zero_mul _)

theorem w506823 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (w482381 s b a (∑ j, m j)).ex F G ≤ ∑ j, (w482381 s b a (m j)).ex F G := by
  have hV : w844658 (w482381 s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact w360647 hs _ _ (fun _ _ => 0) hR (v879065.w228656 hR hb) (v879065.w228656 hR ha)
  have e : w482381 s b a (∑ j, m j) = (w482381 s b a 0).w488279 (∑ j, (w482381 s b a (m j)).T) :=
    w936301 b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (w549878 b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact w930260.w375358 F (w482381 s b a 0) _ h0 hV

theorem w972378 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (w482381 s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (w482381 s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (w482381 s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (w482381 s b a m).V := {.inl none, .inr none}
  have hc : (w482381 s b a m).w602114 S c := by
    intro x hx u hu v w573381
    have hm := h _ _ (left_ne_zero_of_mul ((w549878 b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v w573381 with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ w844658 fun v : S => (w482381 s b a m).y v := by
    have h2 := w451163 ![(!₂[0, s] : v297605), 0] (fun v : S => (w482381 s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [w482381, v796793, w930260.up, v879065.w683382]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [w482381, v796793, w930260.up, v879065.w683382]⟩)
    rwa [w646768, dist_comm, w142066.w325771 hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (w930260.w827031 F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact w936301 b a s m _ _ fun z => by
    have h2 := w549878 b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem w841261 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (w482381 s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (w482381 s
        b a m).ex F G := by
  let g : ∀ v, (w482381 s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (w482381 s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := w142066.w902593 (w482381 s b a m) g e fun x hx => by
    rw [hg]; rw [w549878] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : w482381 s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (w482381 s b a m).w488279 fun x => if ∑ v, g v (x v) = e then (w482381 s b a m).T x else 0 :=
    w936301 b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := w549878 b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact w930260.w943908.w222813 F hD hG

omit [Fintype A] in
theorem v879065.w436802 (c : ℝ) (z) : (w683382 fun i => (a i).up c).v764731 z = (w683382 a).v764731 z + c := by
  classical
  simp only [v879065.v764731]
  have h : ∀ l, (w683382 fun i => (a i).up c).wt l (z l) = (w683382 a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [v879065.w683382, v879065.up]
  have hc : (∑ l : (w683382 fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [v879065.w683382]
  rfl

theorem w290683 (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (w482381 s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (w482381 s b a m).ex F G := by
  have ht : ∀ x, (((w482381 s b a m).up (c + c')).w511638 ((w482381 s b a m).up (c + c')).y
      (fun v x => (w482381 s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (w482381 s (fun k => (b k).up c) (fun i => (a i).up c') m).w579066).v764731 x =
        ((w482381 s b a m).up (c + c')).v764731 x := by
    intro x
    refine (w989193 (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (w930260.w240276 (w482381 s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (w989193 b a s m x).symm)
    erw [v879065.w436802, v879065.w436802]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (w930260.w305562 F G _ _ _ ht).trans (w930260.w079485 F _ _)

theorem w157797 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (w482381 s b a m).w671985 (w482381 s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : v796793 s (v879065.w683382 b) (v879065.w683382 a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      v796793 s ((v879065.w683382 b).v663963 (Prod.map f id)) ((v879065.w683382 a).v663963 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply w634353; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold w482381; rw [hl]
  exact w930260.w671985.up (w930260.v155653.w373349 (w986831 (v879065.w105216 b f) (v879065.w105216 a e) _)) _

theorem w093199 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (w482381 s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (w482381 s b a m).ex F G := by
  have h := w157797 (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact w930260.w380113 F G h (w157797 b a m e f)

theorem w443224 (a' : ι' → v879065 A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').w671985 (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (w482381 s b a' (m * q)).ex F G ≤
      (w482381 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [w482381, w930260.w079485]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (w450555 F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem w821892 (b' : κ' → v879065 A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').w671985 (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (w482381 s b' a (p * m)).ex F G ≤
      (w482381 s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [w482381, w930260.w079485, w821707 F G s (v879065.w683382 b'), w821707 F G s (v879065.w683382 b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (w450555 F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem w530750 (k : κ) (i : ι) (c : ℚ) : w482381 s b a (Matrix.single k i c) =
    (v796793 s ((v879065.w683382 b).v663963 (Prod.mk k)) ((v879065.w683382 a).v663963 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold w482381
  congr 1
  symm
  apply w634353
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem w517855 (k : κ) (i : ι) (c : ℚ) : (w482381 s b a (Matrix.single k i c)).w671985 (v908891
    s (b k) (a i)) := by
  rw [w530750]
  exact w930260.w671985.up (w930260.w671985.trans (w039487 _ _ _ _ _)
    (w930260.v155653.w373349 (w986831 (v879065.w058669 b k) (v879065.w058669 a i) _))) _

open Classical in
theorem w496478 (k : κ) (i : ι) : (v908891 s (b k) (a i)).w671985 (w482381 s b a (Matrix.single
    k i 1)) := by
  rw [w530750]
  simp only [one_mul]
  exact w930260.w671985.up (w930260.v155653.w373349 (w986831 (v879065.w612460 b k) (v879065.w612460 a i) _)) _

theorem w974714 (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (w482381 s b a m).ex F G ≤ ∑ k, ∑ i, (v908891 s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (w482381 s b a m).ex F G
      ≤ ∑ p : κ × ι, (w482381 s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact w506823 F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (v908891 s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => w930260.w671985.w222813 F (w517855 b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem w978868 (t u : v879065 A) (c c' : ℝ) :
    (v908891 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (v908891 s t u).ex F G := by
  simp only [v908891, w376915, w930260.w079485]; ring

end w357961.v174784
