import P.M62678
import P.M38878
import P.M31250
import P.M64377

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w093005 w451514 w183838 v931748 w049056 w665140)

namespace w827254

theorem w232422 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end w827254

theorem w987423 : w827254 := by
  intro w127311 w825991 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' w917482 w225853
  have key : ∀ j ≤ s, ∀ F ∈ w793878 p n k ρ u g τ γ j,
      ev (w080701.w702044 p) (fun _ : ι => n) (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, w532567⟩ := w127311 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact w825991 ι s n k hn τ p (w665140 n k γ j) b hle m z' w917482
        (w225853 _ (w827254.w232422 p _ n (w093005 k) _ _ _ _ (by omega : j + 1 ≤ s) w532567))
  exact key s le_rfl

end w439130.w906888.w735106

end

noncomputable section
namespace w439130.w906888.w735106
open w439130.E.w735106 (w582906 w927159 w093005 w029735 w451514 w665140 w438915 w455204 w885182)

private theorem w971543 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold w582906
  push_cast
  ring

private theorem w503343 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(w582906 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [w971543]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem w445783 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : w665140 n k γ i ≤ 3 * k ^ 5 := by
  have hc := w503343 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold w665140
  linarith

private theorem w148096 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (w528902 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : w029735 n k * (w665140 n k γ i : ℝ) ≤ w451514 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have w221876 : (0 : ℝ) < (w582906 n k : ℝ) := by rw [w971543]; positivity
  have hr0 : (0 : ℝ) ≤ (w582906 n k : ℝ) * γ i := mul_nonneg w221876.le w528902
  have hD1 : (w665140 n k γ i : ℝ) ≤ (w582906 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold w665140
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have w750152 : (w665140 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast w445783 hk hn hγ
  have hA : 1 / (w582906 n k : ℝ) * (w665140 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (w582906 n k : ℝ) * (w665140 n k γ i : ℝ)
        ≤ 1 / (w582906 n k : ℝ) * ((w582906 n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [w971543]
          field_simp
  have hB : w455204 k * (w665140 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ w455204 k := by unfold w455204; positivity
    calc w455204 k * (w665140 n k γ i : ℝ) ≤ w455204 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left w750152 hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold w455204
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (w582906 n k : ℝ) + w455204 k) * (w665140 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (w885182 k : ℝ) := by unfold w885182; push_cast; positivity
  unfold w029735 w451514
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (w885182 k : ℝ) - (1 / (w582906 n k : ℝ) + w455204 k) / (w885182 k : ℝ) *
      (w665140 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (w582906 n k : ℝ) + w455204 k) * (w665140 n k γ i : ℝ)) /
          (w885182 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

theorem w958906 : w723055 := by
  intro ι n s k τ γ g hn hnk hτ w167722
  have hk : 1 ≤ k := by omega
  have w532320 : 0 < k := by omega
  have e : w438915 n k = 12 * ((n + 1) * k ^ 5) := by unfold w438915 w582906; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (w582906 n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold w927159
    apply Nat.ceil_le.2
    rw [w971543]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, w528902, hγ⟩ := w167722 i hi
    refine ⟨?_, ?_, w148096 hk hnk w528902 hγ⟩
    · unfold w665140
      push_cast
      linarith [Nat.le_ceil ((w582906 n k : ℝ) * γ i)]
    · have hc := w503343 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right w532320 (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right w532320 (by norm_num)
      rw [e]
      unfold w665140
      linarith
  · have w747348 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have w583709 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right w532320 (by norm_num)
    have w462446 : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right w532320 (by norm_num)
    rw [e]
    unfold w093005
    linarith

end w439130.w906888.w735106

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900
open w439130.E.w735106 (w056039 w568198 w147868 w582906 w927159 w093005 w232697 w451514 w183838 v931748 w049056 w737806 w811319 w665140 w438915 w858058 w826001)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem w378283 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : v129527 K dep} (h₁ : P ∈ w271546 p dep K ω₁ a)
    (h₂ : P ∈ w271546 p dep K ω₂ b) :
    P ∈ w271546 p dep K ω (x * a + y * b) := w606670.2 fun m hm => by
  have e : ∀ m : v174850 dep, v957260 p (fun l => x * ω₁ l + y * ω₂ l) m =
      x * v957260 p ω₁ m + y * v957260 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [v957260]
    | add a b ha hb => rw [w763942, w763942, w763942, ha, hb]; ring
    | single v c => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (w946431 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₂ m hm) hy

private theorem w802198 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : v129527 K dep) ∈ w271546 p dep K ω x := by
  refine w288042 hx ?_
  simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem w180462 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    w665140 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ w438915 n k := by
  have h1 : ⌈(w582906 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [w582906]
    push_cast
    ring)
  have w857491 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := w857491 4 (by norm_num)
  have h3 := w857491 3 (by norm_num)
  have h4 := w857491 1 (by norm_num)
  have e : w438915 n k = 12 * ((n + 1) * k ^ 5) := by rw [w438915, w582906]; ring
  have w694113 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [w665140, e, w694113]
  omega

theorem w362904 : w201212 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn w905775 _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨w581514, w430765, w652317⟩ := hN ι n s k τ γ g hn w905775 hτ hγ
  have law := hH ι Unit n s k hn τ p (w080701.w702044 p)
  have phi := hΦ ι Unit n s k hn τ p (w080701.w702044 p)
  have rel := hR ι κ n s k hn w905775 τ u p ρ E hτ hρ
  have w031609 := hP ι κ n s k hn w905775 τ u g p ρ E hτ
  have w496734 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have w671070 : 4 * (w438915 n k : ℝ) + 2 * k ≤ w093005 k := by exact_mod_cast w652317
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w465394 : (0 : ℝ) ≤ w438915 n k := Nat.cast_nonneg _
  generalize w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ = Φ at phi rel w031609 ⊢
  have mul : ∀ {a b : ℕ} {F G : v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => n},
      F ∈ w271546 p _ _ (w183838 n k τ) a →
      G ∈ w271546 p _ _ (w183838 n k τ) b → v931748 p _ n k hn τ (a + b) (F * G) =
          v931748 p _ n k hn τ a F * v931748 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [v931748, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF)
        (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => n},
      F ∈ w271546 p _ _ 1 d →
      v931748 p _ n k hn τ a F ∈ w271546 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k,
      Φ A ∈ w271546 p _ _ (w183838 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ w271546 p _ _ 1 (n * k) :=
          fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (w378283 (x := ((n + 1) * k ^ 2 : ℕ))
        (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2
                     (w581514 l).2) hA hA)
    refine ⟨w288042 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P w773064
  obtain ⟨d1, d2, d3⟩ := w430765 i hi
  have w376859 : (n : ℝ) * k + w665140 n k γ i ≤ w438915 n k := by exact_mod_cast d2
  have wt : Φ P ∈ w271546 p _ _ (w183838 n k τ) (w665140 n k γ i) := by
    refine w288042 ?_ ((phi P).2.2.1 _ _ w773064.1.1
        (w378283 (Nat.cast_nonneg (w582906 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (w581514 l).1) w773064.1.2 w773064.1.1)).1
    linarith
  have w237790 := w288042 w376859 (dg (w665140 n k γ i) (cof P w773064.1.1).2)
  refine ⟨wt, ?_⟩
  rw [w170331]
  refine Submodule.mem_sup_right ⟨⟨w288042 (by linarith) w237790, ?_⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : v931748 p _ n k hn τ (w665140 n k γ i) (Φ P) ∈ w271546 p _ _ (w183838 n k τ) (w665140 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * w665140 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ w439130.E.w735106.w029735 n k := by unfold w439130.E.w735106.w029735 w439130.E.w735106.w455204; positivity
    refine w288042 (by linarith) (w378283 (y := ∑ l, |w716883 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |w716883 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [w716883, w232697, w183838, w439130.E.w735106.w077719]; ring)
    · exact le_of_eq (by simp only [w716883, w232697, w183838, w439130.E.w735106.w077719]; ring)
    · simpa only [w183838, w439130.E.w735106.w077719, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g i f} ⊔
    w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ⊔ null p
        (w080701.w702044 p) n (w093005 k)
      (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u) (w451514 k γ) (w171754 p n (w829441 s) g) i :=
          ⟨_, rfl⟩
  have s1 : Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g i f} ⊔
    w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u)
      (w451514 k γ)
    (w171754 p n (w829441 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ v931748 p _ n k hn τ (w438915 n k) (Φ X) ∈ S * w271546 p _ _ 1 (2 * (w438915 n k : ℝ)) :=
    ⟨(S * w271546 p _ _ 1 (2 * (w438915 n k : ℝ))).comap (({
      toFun := v931748 p _ n k hn τ (w438915 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[w080701.w702044 p] _) ∘ₗ Φ.toLinearMap),
          fun _ => Iff.rfl⟩
  have w320304 : g i ≤ k := (hγ i hi).1
  have w570199 : ∀ j ≤ i, null p _ n k (w754248 p n ρ) τ γ (w171754 p n u g) j * w271546 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j w658672 =>
      rw [w170331, Submodule.sup_mul]
      refine sup_le (w658672 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (w512847 _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have w654594 := w180462 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, w438915 n k = w665140 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * w438915 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * w438915 n k by omega)
      have e := mul w (w288042 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (w826001 p _ n _ _ _ _ _ hj hw))
          (w288042 hb' (dg b (cof A hA).2))
  have w641148 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 w773064.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (w570199 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((w512847 _).2 (mul_le_mul' s1 le_rfl (w031609 i hi w320304 A hA).2))
    · exact (w512847 _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, w438915 n k = w665140 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ w438915 n k := Nat.cast_le.2 (by omega)
  have w209661 : (g i : ℝ) ≤ k := Nat.cast_le.2 w320304
  have e := mul wt (w802198 (Nat.cast_nonneg a))
  have e1 : v931748 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k hn τ a 1 =
      w858058 p _ n hn ^ a := by
    rw [w858058, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [w512847, e] at w641148
  obtain ⟨α, β, γ', hα, hβ, hγ', w313712⟩ := (w496734 ⟨i, hi⟩).2 a (g i)
  have w094317 : w171754 p n (w829441 (ι := ι) s) g i f = w199037 p _ _ (X (w147868 ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [w171754, w829441, w439130.E.w735106.w024830, hi, dite_true]
  rw [← w094317] at w313712
  have hb := (w496734 ⟨i, hi⟩).1
  generalize v931748 p (w080701.w702044 p) n k hn τ (w665140 n k γ i) (Φ P) = T at w641148 w237790 ⊢
  rw [← mul_one T, w313712, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul w641148 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (w157166.trans (w288042 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (w288042 (by linarith) (w294710 w237790 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
        (w288042 (by linarith) (w294710 w237790 hγ'))

end w439130.w906888.w735106

end

end

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w147868 w568198 w093005 w307856 w913770 w858058 w775501 w174619)

private theorem w125452 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m k' : ℕ)
    (hk : 1 ≤ k') (r : w300491 p σ (v129527 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ w783971 p K (m + 1) k' r := by
  let v : v973332 (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have w795580 := w174619 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact w795580.ge
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [w795580]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

private theorem w979499 {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ) (j : Fin s) :
    w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      w307856 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (w699046 u)
          (Sum.inr ((j, ()), 1)) := by
  simp [w754248, w126728, w307856, w913770]

theorem w182520 : w654932 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have w121855 : 1 ≤ w093005 k := by
      have w376869 := Nat.one_le_pow 8 k hk
      unfold w093005
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      w125452 p (w080701.w702044 p) m (w093005 k) w121855
          (w754248 p (m + 1) (w126728 (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [w979499]
    exact w775501 ι Empty Unit n s k hn τ Empty.elim (w699046 u) p j () a G

end w439130.w906888.w735106

end
