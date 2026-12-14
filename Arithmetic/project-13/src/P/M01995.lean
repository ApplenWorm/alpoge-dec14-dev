import P.M74285
import P.M80197
import P.M78262

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w644144

theorem w830313 {q l : ℕ} {J : Finset v642603} (h : v558972 q l ∈ J) : w704569 (v724479 q l) (w886509 J) :=
  w046331.w945478 ((w542097 q l).mono (by simpa using h))

theorem w137874 {g : w328301} {J : Finset v642603} (h : Renaming g.1 J) :
    w704569 (w205776 g (w886509 J)) (w886509 J) :=
  fun ω ω' e => by
    have key := (w046331.w674371.1 h.v308409).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem w994817 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (w513829 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (w423175 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by
        exact_mod_cast (by linarith [w423175 (b + 1)] : 0 < q (b + 1))
      have w641148 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ w513829 (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step

theorem w146985 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : v887503 n q) {I : Finset v642603} {u : W.M.F} {e m J : ℝ} (w513829 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (w423175 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : w328301, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, w205776 γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : w131897 → Γ) (S : Γ → ℤ) (τ : w328301), Indep T (w886509 (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → w205776 τ (w886509 I) = w886509 I →
        w205776 τ (c.X n) = v156606 (c.X n) (S ∘ T) →
        v780494 (fun ω => w205776 τ (w205776 γ (c.X (n - r))) ω ≠ v156606 (w205776 γ (c.X (n - r)))
                 (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.v122109 _, by simp, fun k _ => rfl, fun T S τ _ _ _ w147330 => ?_⟩
    refine (w181844.w344807 fun ω h => ?_).trans
        (le_of_eq (by simp [v780494]) : v780494 (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, w046331.w708128, w147330]
    simp [v156606]
  | succ r ih =>
    intro hr
    obtain ⟨γ, w784540, w675145, w870870, w241438⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have w999132 : k < n := by omega
    have w578897 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, w999132⟩
    let B := c.box i
    have w688841 : B.w688841 = c.idx k := (c.w076362 i).1
    have w369714 : B.w369714 = c.idx (k + 1) := (c.w076362 i).2
    have w315688 : w205776 (B.g p) (c.X k) = v156606 (c.X k) fun ω => (p : ℤ) * w136914 (c.X (k + 1)) ω := by
      have := B.w315688 p
      rw [w688841, w369714] at this
      simpa using this
    have sub : ({v558972 (q k) B.w688841, v558972 (q (k + 1)) B.w369714} : Finset v642603) ⊆ insert (c.name n) I := by
      rw [w688841, w369714]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k w999132)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, w784540.mul ((B.w876644 p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u :=
            dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [w046331.w514767]
      have w713276 : c.name k' ∉ ({v558972 (q k) B.w688841, v558972 (q (k + 1)) B.w369714} : Finset v642603) := by
        rw [w688841, w369714]
        have a1 := w644144.w994817 w513829 hq w423175 (show k' < k by omega) (by omega)
        have a2 := w644144.w994817 w513829 hq w423175 (show k' < k + 1 by omega) (by omega)
        have w747348 := w423175 k
        have w583709 := w423175 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [v887503.name, v558972] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [v887503.name, v558972] at this
          omega
      rw [Renaming.w238273 (B.w876644 p) (Finset.disjoint_singleton_right.2 w713276) (w542097 _ _)]
      exact w870870 k' (by omega)
    · intro Γ T S τ hT hS w517240 w147330
      set Y := w205776 γ (c.X (k + 1)) with hY
      have w245841 : w205776 γ (c.X k) = c.X k := w870870 k (by omega)
      have w473606 : w205776 τ (c.X k) = c.X k := w999899 w517240 (w644144.w830313 (hI k w999132))
      have form : w205776 (γ * B.g p) (c.X k) = fun ω =>
          c.X k ω + (((p : ℤ) * w136914 Y ω : ℤ) : ZMod (q k)) := by
        rw [w046331.w514767, w315688]
        funext ω
        have := congrFun w245841 ω
        simp only [w205776, Function.comp_apply, v156606] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have w407114 := w241438 T S τ hT hS' w517240 w147330
      rw [w578897] at w407114
      have w132368 : w369767 Y := (v724198.w333730 (w423175 (k + 1)) _).w205776 γ
      have w873283 : w704569 Y (w886509 (insert (c.name n) I)) := by
        have w660186 : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact w181844.w161581 (w894829.w276712 (w644144.w830313 w660186) γ)
          (w644144.w137874 w784540)
      have w167664 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm w873283 (w063112.w733382 T fun g => (p : ℤ) ^ r * S g)
      have w777996 := w401992 w132368 w167664 hS'
      have w273001 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (w644144.w994817 w513829 hq w423175 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have w261572 : (0 : ℝ) < q (k + 1) := by
        exact_mod_cast (by linarith [w423175 (k + 1)] : 0 < q (k + 1))
      have w571582 : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ w261572, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (w181844.w344807 fun ω h => ?_).trans
          ((w181844.w278166 w407114 (w777996.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : w205776 τ (fun ω => c.X k ω + (((p : ℤ) * w136914 Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * w136914 (w205776 τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun w473606 ω
        simp only [w205776, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have w694113 : w136914 (w205776 τ Y) ω = w136914 Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [w136914]
        rw [show w205776 τ Y ω = v156606 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [v156606, w694113]
      push_cast
      ring

theorem w781528 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : v887503 n q) {I : Finset v642603} {u : W.M.F} {e m J : ℝ} (w513829 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (w423175 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : v050344 (w886509 I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (w273250 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ w886509 (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    w949109 (w886509 (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := w886509 (insert (c.name n) I) with w512847
  have w660186 : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, w784540, w675145, -, w241438⟩ := w146985 c w513829 hq w423175 hI he hm (n - i) (by omega)
  rw [w660186] at w241438
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have w157548 : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) :=
      fun ω => Int.mul_ediv_cancel' (hS ω).2
  have w284602 : w369767 Z := w824000 _
  have w492126 : Indep (w205776 γ Z) T := Indep.mono hT.symm (w137874 w784540)
      (w063112.w656511 T)
  obtain ⟨γ₁, w508722, w192044⟩ := w063112.w058781 (w284602.1.v908891 hT.1)
      ((w284602.w205776 γ).1.v908891 hT.1)
    (w063112.w083852 hT.symm w492126
        (w063112.w664926 w284602 (w284602.w205776 γ)) fun _ => rfl)
  have w590876 : Indep (c.X n) (w886509 I) :=
    w188743 (w542097 _ _) (w063112.w866709 I)
        (Finset.disjoint_singleton_left.2 hnI)
  have w424222 : Indep (v908891 (c.X n) (w886509 I)) T :=
    Indep.mono hT.symm (w181844.w810160 (w830313 (Finset.mem_insert_self _ _))
      (w114564.w945478 (Finset.subset_insert _ _))) (w063112.w656511 T)
  have w720495 : Indep (c.X n) (v908891 T (w886509 I)) :=
    Indep.mono (w426155 w590876 w424222) (w063112.w656511 _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, w147330, w546120⟩ := w749974 (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (v724198.w333730 (w423175 n) _) w720495
    (w181844.w161581 (w063112.w733382 T fun g => ((S' g : ℤ) : ZMod (q n)))
      (w063112.w918754 T (w886509 I)))
  have w951511 : w205776 τ T = T := funext fun ω => congrArg Prod.fst (congrFun w546120 ω)
  have w517240 : w205776 τ (w886509 I) = w886509 I := funext fun ω => congrArg Prod.snd (congrFun w546120 ω)
  have w133930 : w205776 γ₁⁻¹ T = T := by
    calc w205776 γ₁⁻¹ T = w205776 γ₁⁻¹ (w205776 γ₁ T) := by rw [w192044]
      _ = T := w037094 γ₁ T
  have h1 : w205776 γ₁ (c.X i) = w205776 γ (c.X i) := by
    rw [← hx]
    show x ∘ w205776 γ₁ Z = x ∘ w205776 γ Z
    rw [w508722]
  have w297900 : w369767 (c.X i) := v724198.w333730 (w423175 i) _
  have w632629 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [w046331.w514767, w046331.w514767, w192044, w951511, w133930]
  · have w659517 : v156606 (c.X i) (S ∘ T) = w205776 γ₁⁻¹ (v156606 (w205776 γ₁ (c.X i)) (S ∘ T)) := by
      calc v156606 (c.X i) (S ∘ T) = v156606 (w205776 γ₁⁻¹ (w205776 γ₁ (c.X i))) (S ∘ w205776 γ₁⁻¹ T) := by
            rw [w037094, w133930]
        _ = w205776 γ₁⁻¹ (v156606 (w205776 γ₁ (c.X i)) (S ∘ T)) := rfl
    have w155326 : Loc fun ω => w205776 τ (w205776 γ₁ (c.X i)) ω ≠ v156606 (w205776 γ₁ (c.X i)) (S ∘ T) ω :=
      v724198.w863886 ((w297900.w205776 γ₁).w205776 τ).1 ((w297900.w205776 γ₁).1.v908891 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, w046331.w514767, w046331.w514767, w659517]
    rw [show (fun ω => w205776 γ₁⁻¹ (w205776 τ (w205776 γ₁ (c.X i))) ω ≠ w205776 γ₁⁻¹
        (v156606 (w205776 γ₁ (c.X i)) (S ∘ T)) ω) =
      w205776 γ₁⁻¹ (fun ω => w205776 τ (w205776 γ₁ (c.X i)) ω ≠ v156606 (w205776 γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      w428642 γ₁⁻¹ w155326, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [w157548]; exact (hS ω).1
    have key := w241438 T S' τ hT hS' w517240 w147330
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext w157548] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans w273250
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ w513829.le)
          (by norm_num)
  · have w915716 : v050344 Z u := hu.mono (w114564.w945478 (Finset.subset_insert _ _))
    have w739182 : γ₁ • u = γ • u := by
      have := w915716 (γ⁻¹ * γ₁) (by rw [w046331.w514767, w508722, w037094])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have w210116 : τ • u = u := hu τ w517240
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, w739182]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, w210116, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, w903466.v039638]
    have a0 : (0 : ℝ) ≤ a := a.2
    have w385314 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) :=
          mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem w275788 {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : w080701.w478944 p η l) :
    0 < w170394 η l ∧ ((l / w170394 η l : ℝ≥0) : ℝ) ≤ 2 := by
  have w079641 : (2 : ℝ) ≤ l := h.w079641
  have w406919 : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.w173977, h.w512593]
  have w970058 : 0 < lo η l := by linarith
  have coe : ((w170394 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ w970058.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact w970058, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ w970058]
  linarith

theorem w478423 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {l : ℝ≥0}
    {η δ : ℝ}
    {D : v873289 W} (L : w057328 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 n q)
    {I : Finset v642603}
    {u : W.M.F} (w484628 : w080701.w478944 p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : v050344 (w886509 I) u)
    (hA : w652623 L c I δ u) (w714486 : w922211) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ w886509 (insert (c.name n) I) = c.X i) :
    w856118 (w886509 (insert (c.name n) I)) x ((l / w170394 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := w886509 (insert (c.name n) I) with w512847
  have w915716 : v050344 Z u := hu.mono (w114564.w945478 (Finset.subset_insert _ _))
  obtain ⟨E', w745764, w773761⟩ := w264918 (Fin n → ZMod (p ^ n)) (w824000 (insert (c.name n) I)).1
  let xs : (w131897 → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => w170394 η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : w131897 → Fin n → ZMod (p ^ n)}, w369767 E → ∀ k, w369767 fun ω => E ω k :=
    fun {E} hE k => ((w834876 (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : w131897 → Fin n → ZMod (p ^ n)}, w369767 E → ∀ k, w521195 (xs E k) ∧
      v050344 (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).w228972.w252960 _
        (w551233.w185481 (Nat.sub_le _ _) (comp hE k))).smul _,
      w979112 (((L.good (n - k)).w228972.eqv.v062926
          (w551233.w185481 (Nat.sub_le _ _) (comp hE k))).mono
        (w063112.w733382 (fun ω => E ω k) (v040221 p (n - k)))) _⟩
  have w540398 : w831599 Z u = u := v767560.w999090 ((w140289 Z).1.w014900 (w140289 Z).2) w915716
  have proj : ∀ {E : w131897 → Fin n → ZMod (p ^ n)}, w369767 E → Indep E Z →
      w831599 (v908891 (fun ω => E ω i) Z) (w078492 L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE w478534
    have w934158 := ((w834876 (E := fun k ω => E ω k)).1 hE).2
    have peel : w078492 L n E = xs E i ⊞₂ w381257 (Finset.univ.erase i) (xs E) :=
      w714486 w934158 (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, w209780, hmem, hN⟩ := w525773 w934158 (hxs hE)
    have w252960 : w521195 (w381257 (Finset.univ.erase i) (xs E)) :=
      hN _ (w848504.w381257 ⟨w209780.zero, w209780.smul, w209780.box⟩ fun k _ => hmem k)
    have w279777 : v050344 (fun ω (β : {β // β ≠ i}) => E ω β) (w381257 (Finset.univ.erase i) (xs E)) :=
      w848504.w381257 (w140289 _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have w745856 := w115140.w426155 (E := fun k ω => E ω k) hE i
    have w140098 : Indep (v908891 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono w478534 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (w063112.w656511 Z)
    rw [peel, w639424 w745856 w140098 (w063112.w656511 Z) (hxs hE i).1
        (hxs hE i).2 w252960 w279777 w915716,
      w540398]
  have w872823 : w704569 (fun ω (k : Fin n) => w398963 (p ^ n) (w136914 (c.X k)) ω) Z :=
      fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := w830313 (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [w398963, w136914]
    rw [hk]
  obtain ⟨hF₀, w367104⟩ := w181844.shift w745764 w773761 w872823
  have hF : w369767 fun ω (k : Fin n) => E' ω k + w398963 (p ^ n) (w136914 (c.X k)) ω := hF₀
  have w707145 : Indep (fun ω (k : Fin n) => E' ω k + w398963 (p ^ n) (w136914 (c.X k)) ω) Z := w367104
  have w598021 : w704569 (fun ω => w398963 (p ^ n) (w136914 (c.X i)) ω) Z := fun ω ω' e => congrFun (w872823 ω ω' e) i
  have congr : ∀ w : W.M.F, w831599 (v908891 (fun ω => E' ω i + w398963 (p ^ n) (w136914 (c.X i)) ω) Z) w =
      w831599 (v908891 (fun ω => E' ω i) Z) w := fun w => w542026
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have w694113 := w598021 ω ω' e2
      simp only at w694113
      exact Prod.ext (show E' ω i + w398963 (p ^ n) (w136914 (c.X i)) ω =
          E' ω' i + w398963 (p ^ n) (w136914 (c.X i)) ω' by
        rw [e1, w694113]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have w694113 := w598021 ω ω' e2
      simp only at w694113
      rw [w694113] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' w745764 (Indep.mono w773761 (w063112.w656511 _)
      (w114564.w945478 (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + w398963 (p ^ n) (w136914 (c.X k)) ω) i ⊞₂ u)
      (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF w707145, ← proj w745764 w773761, congr]
    exact (w207485 _ _ _).trans above
  set E₀ : w131897 → ZMod (p ^ (n - i)) := v040221 p (n - i) ∘ fun ω => E' ω i with w636585
  have w234291 : (v040221 p (n - i) ∘ fun ω => E' ω i + w398963 (p ^ n) (w136914 (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have w293003 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, w636585, w293003, w398963, w136914, Int.cast_natCast]
    rw [w315292 (Nat.sub_le _ _), w551233.w084293 (Nat.sub_le _ _)]
  obtain ⟨w000584, w107959⟩ := w275788 w484628
  have w126438 : w369767 E₀ := w551233.w185481 (Nat.sub_le _ _) (comp w745764 i)
  have w351816 : Indep E₀ Z :=
    Indep.mono w773761 (fun ω ω' e => by simp only [w636585, Function.comp_apply, e])
        (w063112.w656511 Z)
  refine w423217 (w315389 (L.good _).w228972.eqv l) (w979112 w915716 _) w126438 w351816 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / w170394 η l) • u = (l / w170394 η l) • (w170394 η l • y ⊞₂ u) :=
      fun y => by
    rw [w658576, smul_smul, div_mul_cancel₀ _ w000584.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, w903466.v039638]
  have w415429 : dist (w170394 η l • L.G (n - i)
      (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (w170394 η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← w234291]
    exact key
  calc ((l / w170394 η l : ℝ≥0) : ℝ) * _ ≤ ((l / w170394 η l : ℝ≥0) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left w415429 (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right w107959 d0

end w644144

theorem w457061 (w714486 : w922211) : w644144 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum w484628 hq w423175 hI hnI hu hA he hm w273250 i x hx
  have w513829 : 1 < J := by nlinarith [hnum.w536605.2.1, hnum.w536605.2.2]
  exact ⟨w644144.w781528 c w513829 hq w423175 hI hnI hu he hm w273250 i x hx
      (w644144.w275788 w484628).2,
    w644144.w478423 L c w484628 hI hu hA w714486 i x hx⟩

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.v887503 w903466
open w439130.w181769 (v080436 v594492)

namespace w950349

theorem w371930 {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n)
    {E : w131897 → ZMod (p ^ n)}
    {V : w131897 → ℤ} (h : w648824 s E V) :
    w369767 (v040221 p j ∘ E) ∧ v780494 (fun ω => (v040221 p j ∘ E) ω ≠ w398963 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (w884073 hj), (v724198.w344807 fun ω w713276 heq => w713276 ?_).trans h.2⟩
  simp only [Function.comp_apply, v040221, w398963] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end w950349

theorem w674548 (w352537 : w826989) (w549977 : w794693)
    (w400991 : w544833) (w523798 : w135819) : w950349 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs w578897 _ hj hQ w573381 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : w439130.w181769.w885911 s := w439130.w181769.w412563.1 w439130.w181769.w803629 s ok
  obtain ⟨C₁, rfl, w046396⟩ := w439130.w181769.w118736 (C₀ := 10) hA le_rfl 2
      (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, rfl, w424751⟩ := w439130.w181769.w625418 (n := n) (C₀ := 10) hA le_rfl 3
    (w439130.w181769.v836415 (by intro _ _; omega))
  have hcop := w439130.w181769.w412563.1
    (w439130.w181769.w073250 (n := n) (C₀ := 10) hA le_rfl 3 (w439130.w181769.v836415 (by intro _ _; omega))) s ok
  rw [w439130.w181769.w412563] at w046396 w424751
  have w075391 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (w884073 hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.v207317.trans hL.J) two_ne_zero
  have w308795 : s.lam ^ 138 ≤ s.J := (hL.v049081 (by have := K.w093699; omega)).trans ok.2.2.1
  have h3 : R + s.lam * v594492 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.w941266, hL.w165315 (show 2 < 3 by omega), hL.v523752 2]
  have hti : s.w109547 3 ≤ s.w109547 1 := hL.w685472 (by omega)
  have w537465 := hL.w827727 3
  have key : ∀ V, w323743 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * v594492 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        w439130.w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V w604799 hV
    rcases isEmpty_or_nonempty (w353565 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, w573381.mono (by nlinarith [mul_nonneg hL.w885716.le (sq_nonneg (v594492 s))])
          (by linarith [hL.v523752 138]),
        w953472.mono hper (by linarith [hL.w606793 1]) fun p => isEmptyElim p⟩
    have w512847 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := w400991 (T := fun _ : w131897 => ()) (v724198.w873154 w512847).symm w604799.1
    set V' := w205776 g V
    have w058197 : Indep V' Z := v724198.w838602 hind fun _ _ e => congrArg Prod.fst e
    have w859941 : Loc V' := w604799.1.w205776 g
    have hW : w369767 (v156606 (x ∘ Z) V') := w515275 (hsrc p₀).w405995
        (v724198.w838602 w058197.symm fun _ _ e => congrArg x e)
    have w740289 : w439130.w181769.v721114 s Q := by
      have w347544 := (w549977 hs).2.2.2.2.2.2.2
      have w307765 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have w463900 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log w307765 (by exact_mod_cast hQ)
      have w308160 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold w439130.w181769.v721114
      nlinarith
    obtain ⟨v₁, hv₁, -, w267359⟩ := w046396 s ok _ v R B hW w740289 w573381 (by linarith [hL.v523752 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, w106113⟩ := w424751 s ok 𝒮 V' v₁ _ _
        (fun p => b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) w859941 hv₁
      (by linarith) (by linarith [hL.v049081 (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : w439130.w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine w953472.mono ((hper.v873474 w267359).v873474 w106113) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨w904687, w655835⟩ := w950349.w371930 hj hE
      have w305471 := w523798 ((w352537 hs) p).1 hj (hsrc p) (hY p) hpd V' w058197
        (fun ω => by have := hV (g.1.symm ω); simp only [V', w205776, Function.comp_apply];
                       linarith) _ w904687 w655835
      have w059894 : (𝒮 p).v133105 (b p ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 (x ∘ Z) V')) =
          (𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V') := by
        rw [w379801.w046540, w379801.w460046, w379801.w740514 _ hW.1]
      rw [w059894] at hp₂
      have hb := w933315 (A.w420401 p.1 v) (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V')) ((𝒮 p).v133105 (b p))
        (s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).w739804] at w305471
      have := dist_triangle (A.w420401 p.1 w) ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V'))
          ((𝒮 p).v133105 ((Y p).up n E))
      have := dist_triangle (A.w420401 p.1 v₁) (A.w420401 p.1 v ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
        ((𝒮 p).v133105 (b p) ⊞₂ s.w900349 • w851296 (A.res p.1) (v156606 (x ∘ Z) V'))
      change dist _ ((𝒮 p).v133105 (w936722 Z x (b p) s.w900349 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _ at w305471
      change dist _ ((𝒮 p).v133105 ((Y p) (v040221 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.w720961 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : w205776 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g w075391 w859941 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.v115716 n 10 k) := ⟨by have := s.w361384 n 10 k; omega⟩
  have w604799 := (w439130.w181769.w412563.1 (w439130.w181769.w023869 (C₀ := 10) n le_rfl)) s
      ok k 0 w578897
  obtain ⟨u, hu, lift⟩ := key _ w604799 fun ω => by
    have := ZMod.val_lt (v724479 (s.v115716 n 10 k) 0 ω)
    rw [w136914, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ w636585 using w439130.w181769.w412563.1 w439130.w181769.w600892 s ok w604799
  have w073250 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.v873474 w073250).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨w904687, -⟩ := w950349.w371930 hj (w636585 p)
  obtain ⟨g, rfl⟩ := conj' w904687.1 hE.1 fun c => (w904687.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ w904687, (w406459 g _).1]
  have := hp.1 _ (w636585 p)
  have := hp.2
  linarith

end w439130.E.w999802

end

end
