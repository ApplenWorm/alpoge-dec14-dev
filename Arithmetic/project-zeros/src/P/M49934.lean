module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M86618
public import P.M27736
public import P.M90802
public import P.M34066
public import P.M72078
public import P.M20950
public import P.M09968

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w794171

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

set_option maxHeartbeats 800000 in
theorem w548665 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m (fun _ : Unit => g) → w648824.w841544 sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.w514595 sc Q₁ ((w189047.w225257 g).w321324 h η))
      (J₀ : ∀ l : Fin (r + 1), w.w514595 sc Q₀ ((w476590 r g l).w321324 h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      w623087 (v359527.w002081 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun β : Unit × Fin (r + 1) => (J₀ β.2).tow223076.tow889322))
        (Θ ^ (-A)) := by
  obtain ⟨w239153, w491845⟩ := v359527.v034729 hT hH
  refine ⟨w239153, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := w491845 ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := v599355.w465816 w239153 (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g w978939 hSt hrM hr1 hrm hmn w578199 w889606 Q₁ Q₀ _ _ hQ w119461 w538395 J J₀ R hR1 w043364
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w889606.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hSt.ge
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w731313 : Θ ^ c ≤ sc.T := hSt.pow_le
  have w029260 : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w731313
  have w555389 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w731313
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w978939.w712866
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.w910063
  have w018422 : η ≤ 1 / 50 := hSt.w536597.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.w917391 w978939.w804391)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have w379142 := v468098.v426013.w924820 hx (show c' ≤ c by omega) w978939
  have w268732 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) w268732) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 w268732
    have h5 : η ≤ 1 := by linarith [hSt.w536597]
    linarith
  obtain ⟨w106278, w643445, w465659⟩ := hD ce B x sc h η Θ hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ w379142 hce w889606 w285456 w029260
    hSt.eta hi₀ rfl
  have w195375 : (1 : ℝ) ≤ (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ w857782).trans w643445.2.2.1
  have w909999 : (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have w320978 : (1 : ℝ) ≤ (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have w199666 : ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ w320978 (le_max_left cF C)).trans w465659
  have w306346 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w306346).trans w978939.w919198
  have w528228 : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans w978939.w445622
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have w156941 : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have w996621 : Real.log ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right w909999 w404670.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have w044520 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (w578199.1 () _).trans (by exact_mod_cast hmn)
  have w927450 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).w158275 i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact w470689.w715460 hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (w578199.2 ()) i hi
  have w820559 : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have w523108 : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ w650868 (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ w306346 (by omega)
    have w911673 : (h * sc.T) ^ c ≤ sc.Y := w978939.w406919.trans sc.w498222
    linarith
  have w722820 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ w306346).trans w978939.w406919).trans sc.w498222
  have w597482 : (0 : ℝ) ≤ sc.Y := by linarith
  have w050874 : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) w523108 r).trans (pow_le_pow_right₀ w722820 hrn)
  have w829595 : ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right w909999 w404670.le) cF).trans
      (pow_le_pow_right₀ w306346 (by omega))
  have w625366 : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ w722820 (by omega)
  have w103354 : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right w050874 (pow_nonneg w597482 _)) w829595 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg w597482 _) (pow_nonneg w597482 _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right w625366 (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := w538395
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = v359527.w501028 (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = v359527.w200977 (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.w514595 sc Q₁ a) (J₀ : ∀ l, w.w514595 sc Q₀ (a' l)),
      w623087 (v359527.w002081 r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun β : Unit × Fin (r + 1) => (J₀ β.2).tow223076.tow889322))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => v359527.w200977 (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.w539914 h η hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) w106278 (w883580.w481519.w451129 w643445 (le_max_left cF C)) w199666 w889606 w528228 w978939.w314360
      Θ r hr1 hrn w156941 w285456 w555389 hSt.w370372 w996621 (show η ≤ 1 / 10 by linarith [hSt.w536597]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) w044520 w927450 R w820559 w043364 Q₁ Q₀ hQ w119461 w103354 J J₀
  have w137697 := key _ (by rw [Base.w996055, w470689.w993732 hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (w578199.2 ())]) _
    (fun l => (w470689.w918077 hh hη w018422 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (w578199.2 ()) r l).symm) J J₀
  intro X hX
  refine (w137697 X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le w650868 (neg_le_neg (Nat.le_ceil A))

end w920300.v599355.w794171
