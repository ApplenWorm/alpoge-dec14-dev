import P.M97351
import P.M93290
import P.M01451

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130 w439130.E
open w439130.G (w036615)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w548518)

def w374670 {ι V : Type} (q : ℕ) (w892880 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (w892880 l - e v l)

private theorem w840289 {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem w062109 {A : v746865} {d : v622112 A} {T : w439130.w673368} {K : w444176 d
    T.n}
    {s : w560388.w816080} {m : ℕ} (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) :
    w554842 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.w049450.card
  have hm : 0 < m := hk.2.2.trans_le hyp.w470813
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have w699658 : T.k ≤ K.Q := hyp.w470813.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.w049450.dep, hyp.w992493, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (w036615 T.dep) ≤ Fintype.card T.ι * T.n :=
          w300987.w539704 T.dep T.n fun l => (hyp.w049450.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.w470813) (hk.2.1.trans hyp.w470813)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => w756867 (r.K T.o)).sum :=
          w840289 _ _ fun r _ => w548518 _
      _ ≤ T.k := hyp.w049450.size
      _ ≤ K.Q := w699658
  · have w693142 := hyp.w049450.rule r hr
    have hK := w693142.2.1
    unfold v922959.K at hK
    rw [w689164.w103885] at hK
    have hc : (w667447.c r.ω r.γ : w439130.w667447 T.ι T.V).v364617 T.k :=
      ((w689164.w902125 _ _).1 hK.1).1
    have hS : (w667447.t r.z r.T r.θ : w439130.w667447 T.ι T.V).v364617 T.k :=
      (w689164.w902125 _ _).1 (by simpa only [v922959.S] using w693142.1)
    simp only [w667447.v364617] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have w225198 := w693142.2.2 f hf
    have ht : (w667447.t T.o {f.ϖ} (f.g + r.θ) : w439130.w667447 T.ι T.V).v364617 T.k :=
      ((w300987.w440872 T hyp.w049450 r hr).2 f hf).2
    simp only [w667447.v364617] at ht
    have w630859 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast w699658
    refine ⟨w225198.1, mul_nonneg w225198.2 s.w161285.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.w880545 w225198.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem w193822 {A : v746865} {d : v622112 A} (T : w439130.w673368) {K : w444176 d T.n}
    (a : v235887 K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.w919035) (hQ' : K.Q ^ 12 ≤ Q') (w573381 : w077423 T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.w734448 l) ∧ (∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) ∧
      w374670 a.q a.w734448 y e T.o = 0 ∧
      ∀ v ∈ T.small, w874569 K a.q a.w734448 (w374670 a.q a.w734448 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have w190203 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have w970897 : (0 : ℝ) < Q' := (h.w108856 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : w439130.v023688 (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ w970897]
      linarith [(w573381.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.w705503.le (h.w108856 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (w439130.v023688 (y v l)) := by
          rw [w439130.v023688, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log w190203]
  have he : ∀ v l, e v l ≤ a.w734448 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (w573381.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.w734448 l * Real.log q := (a.w592179 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.w705503.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.w734448 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [w374670, w573381.zero], fun v hs => ?_⟩
  · calc |((w374670 a.q a.w734448 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.w734448 l - e v l) := by
          simp [w374670, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.w734448 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.w734448 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := w573381.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [w374670, h0]⟩

end w403962.w816080
