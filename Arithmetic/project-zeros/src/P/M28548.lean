import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M27301
import P.M13739
import P.M75715

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem w919805 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem w186783 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem w894308 (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), w484103 K L ψ I = ψ g := by
  unfold w484103
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨v254319 K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem w783197 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ w484103 K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (v043024.w067565 m).2, by rw [w985646, map_one, Units.val_one]⟩

private theorem w545521 (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ w988379 K L p ∧ IsCoprime p m ∧ v254319 K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ w484103 K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ w988379 K L p ∧ IsCoprime p m ∧ v254319 K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, w527694, rfl⟩ := hx
    exact ⟨p, w186783 p hp, w527694,
      w737408 ψ hp (w186783 p hp)⟩
  | one => exact w783197 ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, w632629, w812727, w513829⟩ := hy
    obtain ⟨h0, hc⟩ := v043024.w272714 ⟨hI0, hIm⟩ ⟨w632629, w812727⟩
    exact ⟨I * J, h0, hc, by rw [w782079 ψ hI0 w632629, hI, w513829, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have w462571 : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        w484103 K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact w783197 ψ m
      | succ n ihn =>
        obtain ⟨J, w632629, w812727, w513829⟩ := ihn
        obtain ⟨h0, hc⟩ := v043024.w272714 ⟨w632629, w812727⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [w782079 ψ w632629 hI0, w513829, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact w462571 _

private theorem w562256 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem w697248 (m : Ideal (𝓞 K)) (hidx : w618426 K L m = Module.finrank K L) :
    Finite (v043024.w471688 K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [v043024.w619487, hidx]
  exact Module.finrank_pos.ne'


theorem w333165 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (w919261 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p)
    (hidx : w618426 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ w988379 K L p ∧ IsCoprime p m ∧ v254319 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → w139705 K L m I ⊤ →
      w484103 K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (w484103 K L ψ I = 1 ↔ w139705 K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := w697248 m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := w919805 ψ hψ
  have w477261 : ∀ a : 𝓞 K, w930419 K L m a → w484103 K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (v043024.w901511 ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, v043024.w509951 m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → w139705 K L m J J' →
      w484103 K L ψ J = w484103 K L ψ J' := by
    rintro J J' w513829 hJ' ⟨a, b, A, B, ha, hb, hA, hB, w106705, w536209, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have w718680 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨w718680, hnB⟩
    have e := congrArg (w484103 K L ψ) heq
    rw [w782079 ψ hpa w513829, w782079 ψ hsa hnA, w782079 ψ hpb hJ',
      w782079 ψ w718680 hnB, w477261 a ha, w477261 b hb, w979634 hab ψ w919261 hA w106705,
      w979634 hab ψ w919261 hB w536209] at e
    simpa using e
  let χ : v043024.w471688 K L m → ℂ := fun x => w484103 K L ψ (Classical.choose (v043024.w883925 x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (w513829 : J ≠ ⊥ ∧ IsCoprime J m),
      χ (v043024.w840589 w513829) = w484103 K L ψ J := by
    intro J w513829
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (v043024.w883925 (v043024.w840589 (M := L) w513829))
    exact hconst _ _ hJ'.1 w513829.1 ((v043024.w827259 hJ' w513829).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := w894308 ψ (Classical.choose (v043024.w883925 x))
    exact ⟨g, hg.symm⟩
  let f : v043024.w471688 K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, w632629, w812727, w513829⟩ := w545521 ψ m hsurj g
    exact ⟨v043024.w840589 (M := L) ⟨w632629, w812727⟩, Subtype.ext (by simp only [f, hχ, w513829])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [v043024.w619487, hidx, w562256 ψ hψ])
  constructor
  · intro h1
    have e : f (v043024.w840589 (M := L) ⟨hI0, hIm⟩) = f (v043024.w840589 (M := L) (v043024.w067565 m)) :=
      Subtype.ext (by simp only [f, hχ, h1, w985646])
    exact (v043024.w827259 _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem w150928 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (w919261 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p)
    (hidx : w618426 K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ w988379 K L p ∧ IsCoprime p m ∧ v254319 K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → w484103 K L ψ I = 1 →
      w139705 K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (w484103 K L ψ I = 1 ↔ w139705 K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := w697248 m hidx
  have := v043024.w590937 K L m
  have w721472 : ∀ (J J' : Ideal (𝓞 K)) (w513829 : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      w484103 K L ψ J = w484103 K L ψ J' → v043024.w840589 (M := L) w513829 = v043024.w840589 hJ' := by
    intro J J' w513829 hJ' heq
    obtain ⟨g, hg⟩ := w894308 ψ J'
    obtain ⟨N, w595136, w194011, hN⟩ := w545521 ψ m hsurj g⁻¹
    have w815254 : N ≠ ⊥ ∧ IsCoprime N m := ⟨w595136, w194011⟩
    have w313712 : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : w484103 K L ψ (J * N) = 1 := by
      rw [w782079 ψ w513829.1 w595136, heq, hg, hN, w313712]
    have h2 : w484103 K L ψ (J' * N) = 1 := by
      rw [w782079 ψ hJ'.1 w595136, hg, hN, w313712]
    have r1 := (v043024.w827259 (M := L) (v043024.w272714 w513829 w815254) (v043024.w067565 m)).mpr
      (h _ (v043024.w272714 w513829 w815254).1 (v043024.w272714 w513829 w815254).2 h1)
    have r2 := (v043024.w827259 (M := L) (v043024.w272714 hJ' w815254) (v043024.w067565 m)).mpr
      (h _ (v043024.w272714 hJ' w815254).1 (v043024.w272714 hJ' w815254).2 h2)
    have e1 : v043024.w840589 (M := L) w513829 * v043024.w840589 w815254 = 1 := by
      rw [← v043024.w368251, ← v043024.w533712]; exact r1
    have e2 : v043024.w840589 (M := L) hJ' * v043024.w840589 w815254 = 1 := by
      rw [← v043024.w368251, ← v043024.w533712]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ w484103 K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, w632629, w812727, w513829⟩ := w545521 ψ m hsurj g
    exact ⟨J, ⟨w632629, w812727⟩, w513829⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → v043024.w471688 K L m :=
    fun v => v043024.w840589 (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), w484103 K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := w894308 ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (w513829 : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨w484103 K L ψ J, hmem J⟩ = v043024.w840589 w513829 := fun J w513829 =>
    w721472 _ _ _ w513829 (Classical.choose_spec (hV ⟨w484103 K L ψ J, hmem J⟩)).2
  have w391614 : Function.Surjective G := by
    intro x
    obtain ⟨J, w513829, rfl⟩ := v043024.w883925 x
    exact ⟨_, hG J w513829⟩
  have hbij : Function.Bijective G := w391614.bijective_of_nat_card_le (by
    rw [v043024.w619487, hidx, w562256 ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨w484103 K L ψ I, hmem I⟩ = G ⟨w484103 K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (v043024.w067565 m)]
      exact (v043024.w827259 _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [w985646] using this

end

end w507089

end v648205
