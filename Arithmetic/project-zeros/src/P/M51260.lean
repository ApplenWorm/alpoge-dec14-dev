module
public import P.M82874
public import P.M91349
public import P.M61656
public import P.M88703
public import P.M31082
public import P.M70164
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w567058

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.w450190

theorem w024019 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, v477383.w318935 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      w530770 ((v477383.w482450 hν (s, 1) σ' R fun v => w479061 e (fun α => (J α).tow223076.tow889322) (ν v)).Y
               (fun o => w961946 (B' o) (Z o))) (w851296 w.A.tow058570 B') ≤
        ∑ π, w530770 ((v477383.w482450 hν (s, 1) σ' R fun v =>
              w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y
              (fun o => w961946 (fun i => B' o (w109165 e π i)) (fun i => Z o (w109165 e π i))))
            (w851296 w.A.tow058570 fun o i => B' o (w109165 e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := w920300.v476208.w868051 hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi w475534 J k ν hν w809222 w602379
    w198784 σ' hσ' w558947 w293437 hΛ R hR1 w043364 s w167635 hs B' Z w182151
  have w332186 : cf ≤ c := le_trans (le_max_left _ _) hc
  have w533980 : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, w889322 w (ZMod (Q α)) := fun α => (J α).tow223076.tow889322 with hJ'
  set X : w131897 → Box Q := fun o => w961946 (B' o) (Z o) with w836095
  have hX : w369767 X := v477383.w723595 w876560 (v908891 B' Z) w182151
  set w220291 := fun o => split e Q (X o) with w392856
  have hXs : w369767 w220291 := w263571 e Q hX
  obtain ⟨w334336, w568209⟩ := (w834876 (E := fun x o => w220291 o x)).mp hXs

  set t : ℝ≥0 := σ' with w709570
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have w038255 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have w220706 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card w776805 := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ w776805) = Fintype.card Pl + Fintype.card w776805 := Fintype.card_sum
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have w879478 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w057238 : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ Fintype.card σ := by
    rw [hn, w220706]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have w517172 : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ sc.T := le_trans w057238 (le_trans w463283 w879478)
  set R' := R / Fintype.card (Pl ⊕ w776805) with w670018
  have w181890 : Fintype.card (Pl ⊕ w776805) * R' ≤ R := Nat.mul_div_le R _
  have w563467 : R' ≤ R := Nat.div_le_self R _
  have w660186 : ∀ v x, v477383.w790130 (v975481 e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ w776805) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact w021856 e J (ν v) x ht (w149812 hT sc.w935568 w038255 hn1 w517172 hR1)
  have w532320 : 0 < k := by omega
  have hpi := v477383.w253849 hν w167635 w532320 ht w181890 (fun v => v975481 e J' (ν v)) w660186 w220291 hXs
  set cc : Pl ⊕ w776805 → w.A.M.F := fun x =>
    (v477383.w482450 hν (s, 1) t R' fun v => v975481 e J' (ν v) x).Y fun o => w220291 o x with hcc
  set w396367 : Pl ⊕ w776805 → w.A.M.F := Sum.elim
      (fun π => (v477383.w482450 hν (s, 1) t R fun v => v975481 e J' (ν v) (Sum.inl π)).Y fun o => w220291 o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => w220291 o (Sum.inr i)) with w223204
  have hcd : ∀ x, dist (cc x) (w396367 x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact v477383.w046047 hν w167635 w532320 ht w563467 (fun v => v975481 e J' (ν v) (Sum.inl π))
        (fun v => w660186 v _) _ (w334336 (Sum.inl π))
    · exact v477383.w914079 hν w167635 w532320 ht (J' (e (Sum.inr i))) (w660186 ⟨0, w532320⟩ (Sum.inr i)) _
        (w334336 (Sum.inr i))
  have w034555 : ∀ x, v050344 (fun o => w220291 o x) (cc x) ∧ (cc x).v463997 = 0 := fun x =>
    ⟨(v477383.w482450 hν (s, 1) t R' fun v => v975481 e J' (ν v) x).fix _ (w334336 x),
      (v477383.w482450 hν (s, 1) t R' fun v => v975481 e J' (ν v) x).mean _ (w334336 x)⟩
  have w371705 : ∀ x, v050344 (fun o => w220291 o x) (w396367 x) ∧ (w396367 x).v463997 = 0 := by
    rintro (π | i)
    · exact ⟨(v477383.w482450 hν (s, 1) t R fun v => v975481 e J' (ν v) (Sum.inl π)).fix _ (w334336 _),
        (v477383.w482450 hν (s, 1) t R fun v => v975481 e J' (ν v) (Sum.inl π)).mean _ (w334336 _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (w334336 (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (w334336 (Sum.inr i))⟩
  have w046396 := w377017 w568209 w034555 w371705
  have w451795 := w014819 e B' Z w182151 w396367 w371705
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
    have h2 : sc.T ^ c ≤ g.β := w106278.2.2.2.1
    nlinarith
  have w290677 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ w332186) hG
  have w847125 : ∀ i : w776805, w530770 (w396367 (Sum.inr i)) (w851296 w.A.tow058570 fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have w286148 : w369767 (v908891 (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : v527728 f := w904530 f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact v477383.w723595 hf _ w182151
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w332186) (by positivity)) (hC.w265841 _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)) (hC.w118401 _)
    have w463900 : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.w328857 (e (Sum.inr i))]
    have key := hcf w sc g (w883580.w111917.mono w332186 w106278) w290677 q₀ hC.prime hC.w775467 l L hC.w599225 hC.w773369
      (st (e (Sum.inr i))) m hC.depth (hC.w321324 _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' w463900 (J (e (Sum.inr i))) _ _ w286148
    have w800729 : v156606 (fun o => B' o (e (Sum.inr i))) (w136914 fun o => Z o (e (Sum.inr i))) = fun o => w220291 o (Sum.inr i) := by
      funext o
      simp [v156606, w136914, w220291, X, split, w961946]
    rw [w800729] at key
    exact key

  have hB' : w369767 B' := (w250976.mp w182151).1
  have w484146 := w451069 (w := w) B' hB'
  have hLHS := w279548 e hν (s, 1) t R J' X hX
  have hdist : dist ((v477383.w482450 hν (s, 1) t R fun v => w889322.v361912 (v975481 e J' (ν v))).Y w220291) (w381257 Finset.univ w396367) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ w776805) + ∑ x, dist (cc x) (w396367 x) :=
    le_trans (dist_triangle _ (w381257 Finset.univ cc) _) (add_le_add hpi w046396)
  have hsum : ∑ x, dist (cc x) (w396367 x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card w776805 * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (w396367 x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : w776805 => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w798732 : ∑ i : w776805, w530770 (w396367 (Sum.inr i)) (w851296 w.A.tow058570 fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card w776805 * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : w776805, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => w847125 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := w366186 (w851296 w.A.tow058570 B')
    ((v477383.w482450 hν (s, 1) t R fun v => w889322.v361912 (v975481 e J' (ν v))).Y w220291) (w381257 Finset.univ w396367)
  rw [w484146] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have w632604 : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have w939206 : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [w106278.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.w126749]
  have w032394 := w595755 (p := Fintype.card Pl) (i := Fintype.card w776805) hT w038255 he0 w939206 w533980 w220706 w463283
    (Real.sqrt_nonneg _) w632604
  have w988410 := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have w772995 : (Fintype.card (Pl ⊕ w776805) : ℝ) = Fintype.card Pl + Fintype.card w776805 := by
    rw [hn]; push_cast; ring
  rw [w772995] at hdist
  have w615645 : w530770 (w381257 Finset.univ w396367) (w851296 w.A.tow058570 B') =
      ∑ π, w530770 ((v477383.w482450 hν (s, 1) t R fun v =>
                   w479061 w581582 (fun i => (J (w109165 e π i)).tow223076.tow889322) (ν v)).Y
                   (fun o => w961946 (fun i => B' o (w109165 e π i)) (fun i => Z o (w109165 e π i))))
            (w851296 w.A.tow058570 fun o i => B' o (w109165 e π i)) +
        ∑ i : w776805, w530770 (w396367 (Sum.inr i)) (w851296 w.A.tow058570 fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [w451795, Fintype.sum_sum_type]
    rfl
  rw [hLHS, w044525]
  rw [w044525] at w615645
  have w195663 : 0 ≤ dist ((v477383.w482450 hν (s, 1) t R fun v => w889322.v361912 (v975481 e J' (ν v))).Y w220291) (w381257 Finset.univ w396367) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((v477383.w482450 hν (s, 1) t R fun v => w889322.v361912 (v975481 e J' (ν v))).Y w220291)
      (w381257 Finset.univ w396367) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card w776805) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card w776805 * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) w988410
  have hab := le_abs_self (w530770 (w851296 w.A.tow058570 B')
    ((v477383.w482450 hν (s, 1) t R fun v => w889322.v361912 (v975481 e J' (ν v))).Y w220291) -
      w530770 (w851296 w.A.tow058570 B') (w381257 Finset.univ w396367))
  linarith

end w920300.v307400.w567058
