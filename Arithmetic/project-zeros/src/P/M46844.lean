module

public import P.M65327
public import P.M23067
import P.M67785
import P.M62551
import P.M80661
import P.M94734
import P.M59184
import P.M74183
import P.M70893
import P.M44888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

section Lemmas

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem w094908 {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : w131897 → Box fun a : σ' => q (d (Sum.inl a))} (hX : w369767 X) :
    ∃ U : w131897 → Box (fun b : σ'' => q (d (Sum.inr b))), w369767 (v908891 X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := w264918 (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, w250976.2 ⟨hX, hU, hind.symm⟩⟩

private theorem w112290 {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : w889322 w (Box q)} {e : ℝ}
    (h : w623087 y y' e) : w623087 (w505920 d y) (w505920 d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := w094908 d hX
  have hV : w369767 fun o => w865886 d (v908891 X U o) := w723595 (w230651 d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [w870069 _ X U hU, w870069 _ X U hU]
  exact (v155653.w646289 _ _ _).trans (h _ hV)

private theorem w258465 {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, w889322 w (ZMod (q α)))
    (X : w131897 → Box fun a : σ' => q (d (Sum.inl a))) (hX : w369767 X) :
    (w505920 d (w889322.v361912 F)).Y X = (w889322.v361912 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := w094908 d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have w651203 := w250976.1 hU
  set V : w131897 → Box q := fun o => w865886 d (v908891 X U o) with w885043
  have hV : w369767 V := w723595 (w230651 d) _ hU
  obtain ⟨w512847, w418712⟩ := w834876.1 (show w369767 fun ω α => V ω α from hV)
  have w982931 : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [w885043, w865886, v908891]
  have w643909 : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [w885043, w865886, v908891]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with w099048
  have w254376 : ∀ α, w521195 (x α) ∧ v050344 (fun o => V o α) (x α) := fun α =>
    ⟨w755866 w.A.prod ((F α).mean _ (w512847 α)), (F α).fix _ (w512847 α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := w525773 w418712 w254376
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let w121947 : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map w121947 := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map w121947) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : w381257 Finset.univ x =
      w381257 Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ w381257 Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, w036471 hK hdisj (fun i _ => hxK i), w900014 hK eK _ (fun i _ => hxK i),
      w900014 hK w121947 _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [w099048]; rw [w982931 a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [w099048]; rw [w643909 b]
  have w276029 : v050344 X (w381257 Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (w140289 X).1.w381257 fun a _ => ?_
    have hu : w369767 fun o => X o a := by have := w512847 (d (Sum.inl a)); rwa [w982931 a] at this
    rw [hA a]
    exact v050344.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have w605284 : v050344 U (w381257 Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (w140289 U).1.w381257 fun b _ => ?_
    have hu : w369767 fun o => U o b := by have := w512847 (d (Sum.inr b)); rwa [w643909 b] at this
    rw [hB b]
    exact v050344.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : w521195 (w381257 Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (w517659 hK _ fun b _ => hxK _)
  have w489992 : (w505920 d (w889322.v361912 F)).Y X = w831599 X (w381257 Finset.univ x) := by
    show (push _).Y X = _
    rw [w870069 _ X U hU]
    rfl
  rw [w489992, hsplit, w661912, w106827 w651203.2.2.symm (fun ω ω' he => he) hNB w605284 w276029,
    w181844.w845051 w276029]
  show _ = w381257 Finset.univ _
  exact w660159 fun a _ => hA a

private theorem w917532 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, w889322 w (ZMod (Q α)))
    {y : w889322 w (Box q)} {δ : ℝ} (h : Le w961946 (w889322.v361912 F) y δ) :
    Le w961946 (w889322.v361912 fun a => F (d (Sum.inl a))) (w505920 d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let w137746 : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := w865886 d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [w865886]
        · simp [w865886]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [w865886] }
  have h1 := w854150 h (w230651 d (q := q))
  have h2 := w522502 h1 w137746
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => w961946 a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [w961946] using this
    · funext α
      simp [w961946]
  have h3 := w452072 (w643525 := w961946) hb (fun p r => by
    funext a
    simp [w137746, w865886, w961946]) h2
  have hn : w623087 (push (v663963 w137746 (v477383.w546029 w137746) (w889322.v361912 F))) (w889322.v361912 fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (v663963 w137746 (v477383.w546029 w137746) (w889322.v361912 F))).Y X = (w505920 d (w889322.v361912 F)).Y X from rfl,
      w258465 d F X hX, dist_self]
  have h4 := w257263 h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem w359883 {sc : w816080} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : w889322 w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (w485398 : ∀ b, Nonempty (w.w514595 sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.w514595 sc (Q α) (p α), Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) y δ)
    (w374916 : σ' → ℕ) [∀ a, NeZero (w374916 a)] (hQ : ∀ a, Q (d (Sum.inl a)) = w374916 a)
    (J' : ∀ a, w.w514595 sc (w374916 a) (p (d (Sum.inl a)))) :
    Le w961946 (w889322.v361912 fun a => (J' a).tow223076.tow889322) (w505920 d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = w374916 := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.w514595 sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (w485398 b)
  let J := Equiv.piCongrLeft (fun α => w.w514595 sc (Q α) (p α)) d G
  have w513829 : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := w917532 d (fun α => (J α).tow223076.tow889322) (hA J)
  simp only [w513829] at h
  exact h

private theorem w114238 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (w908310 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le w404670]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg w094685
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log w190203, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log w404670]
  have w441559 : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have w855628 : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have w646646 : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have w350689 : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 w646646, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 w646646
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one w646646.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem w188763 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (w908310 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (w374916 : σ' → ℕ)
    (w561534 : ∀ a, 0 < w374916 a)
    (w375737 : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ w374916 a ∧ lo ≤ Real.log (w374916 a) ∧ Real.log (w374916 a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = w374916 a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose w333723 w308868 using fun b : σ'' =>
    w114238 hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (w908310 (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim w374916 w333723 (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using w561534 a
    · simpa using (w308868 b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using w375737 a
    · simpa using (w308868 b).2

private theorem w364785 {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have w718680 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ w718680.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he w718680.le
  linarith

end Lemmas

theorem w678404 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + w480636) (o + 2 * w480636) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = w505920 d s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 σ' σ'' _ _ _ _ d hT _ hSup w034648 _ _ _ _ hr hR _
    hD w908310 w884369 _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using w884369
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg w404670.le _
  have w829605 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have w928440 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.w890057
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.w414919
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), w505920 d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact w091555 hr hR' hD' (w272972 _ s.rat)
  · intro X hX
    have h1 := w112290 d s.w305471 X hX
    rw [w258465 d (fun α => (s.ζ α).tow889322) X hX] at h1
    exact h1.trans (w364785 w928440 w829605 ho ε)
  · intro δ hA Q' _ hQ' w463900 J'
    obtain ⟨Q, w307765, w375737, hQ⟩ := w188763 d hT.1 w908310 hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (w463900 a).1, (w463900 a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(w307765 α).ne'⟩
    have w485398 : ∀ b, Nonempty (w.w514595 sc (Q (d (Sum.inr b))) (w858600 h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (w034648 (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.w514595 sc (Q α) (w858600 h η P α),
        Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact w879698 (w359883 d Q w485398 hA' Q' w375737 J') (w364785 w928440 w829605 ho δ)

end w920300.w502244
