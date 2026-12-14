module
public import P.M11504
public import P.M63347
public import P.M22662
public import P.M38226
public import P.M61676
import P.M36861
import P.M95714
import P.M06879

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w075803 w075803.w700974

theorem w801159 {R : w913560} (S : v232698 R) (w374330 w978420 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => w374330 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (w578758 : Tendsto (fun i => w978420 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.w113581, w216828 (ζ p) (w374330 p.1) (w978420 p.1) (S.lam p.1))
    (w305471 : ∀ ε > 0, ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), w369767 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : v232698 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.w374330 = w374330 ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : w080701.w630197 p.2, w745122 (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.w113581, q p _ (ζ p)) → ∀ᶠ p in R.w113581, q p _ (S'.ζ p) :=
  ⟨{ S with
      w374330 := w374330
      w978420 := w978420
      w590038 := lim
      w527027 := w578758
      ζ := ζ
      w870895 := zeta
      w305037 := fun _ _ _ k _ w713276 ha hε => w480668.w522722 lim w305471 k w713276 ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, w480668.w021872 w305471 hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem w478078 {A : v746865} (d : v622112 A) {C} (hA : d.w339979 C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : w913560) : ∃ S : v232698 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.w113581, v307400 (S.ζ p) (S.w374330 p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := w480668.w268871 (w472999 d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have w865349 := R.w513829.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : v232698 R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => w682037 b (R.J i)
    w838450 := tendsto_nat_ceil_atTop.comp ((w907137 (by omega)).comp R.w513829)
    w571296 := w865349.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans w894491
    w084376 := by
      filter_upwards [w865349, R.w513829.eventually (w839528 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (w133139 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    w664480 := by nlinarith
    w374330 := fun i => w927159 (R.J i) (Λ (R.J i))
    w978420 := fun i => w394330 (R.J i) (Λ (R.J i))
    w590038 := hκ.comp R.w508728
    w527027 := hκ₁.comp R.w508728
    ζ := fun p => ζ (R.J p.1) p.2
    w870895 := w348734 hT
    w305037 := fun _ _ _ k _ w713276 ha hε => w112409 hT hκ k w713276 ha hε
    lift := fun _ hz j => v768555 hA hb hT hκ hz j }
  have lim := w480668.w426280 (g := fun J => w262536 (v066965 J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => w480668.w365669 (w684300 h.w865349).1 (w684300 h.w865349).2 fun l hl => (h.mem l hl).1)
  have w578758 := w480668.w426280 (g := fun J => w207313 (v066965 J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        w480668.w438767 (w684300 h.w865349).1 (w684300 h.w865349).2 fun l hl => (h.mem l hl).1)
  have w453731 : ∀ᶠ p in R.w113581, w480668.w703644 (v066965 (R.J p.1)) (Λ (R.J p.1)) (w682037 b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [w595602, R.w150986.eventually (w578634 both)] with p w247121 h using h.2 p.2 w247121.1 w247121.2
  have small := (w442390.const_mul √(2 * R.n)).comp (R.w508728.comp R.w150986)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, w374330, keep⟩ := w801159 S (fun i => w262536 (v066965 (R.J i)) (Λ (R.J i)))
    (fun i => w207313 (v066965 (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.w508728)
    (w578758.comp R.w508728) (w453731.mono fun _ h => h.w870895) fun ε hε => by
      filter_upwards [w453731, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.w305471 E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [w374330]
  exact keep (fun p _ ξ => v307400 ξ (w262536 (v066965 (R.J p.1)) (Λ (R.J p.1)))) (w453731.mono fun _ h => h.exact)

end w357961.w560388
