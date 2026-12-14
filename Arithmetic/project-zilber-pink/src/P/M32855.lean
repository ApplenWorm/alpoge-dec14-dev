import P.M13877
import P.M13857

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField w581521.H.w933133 Classical
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ : ℕ}

theorem w755921 {n d A P : ℕ} {η : ℝ} (w512593 : 0 ≤ η) (w260135 : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have w047994 : (2 : ℝ) ≤ P := by exact_mod_cast w260135
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg w512593 P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def w129223 (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : w001338) (hB : w810138.w527224.w710439) (hH : w810138.w527224.w064731) (z : w182391 C ζ) (w133764 : w170503 C) (G : w141995 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (w314287 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ w455416 G.x) (w582664 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ p₀))
  (E : w611616 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z w133764 w314287 e0 hΨ w582664 x0 n₀ hj E
theorem w705567 (tow : ∀ a, ∃ t : Fin G.n → G.K, w145762 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : w870640) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : w377109 G.x →+* ℂ),
    C.w231743 k y → C.v489348 k y η → w261936 D U y → D.v547096 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (v343061 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, v343061 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) < 1) →
    v426013 (w056596 C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl w005232 using w485342 (m₀ := m₀) loc hB hH z w133764 G w314287 e0 hΨ w582664 x0 n₀ hj E
  obtain ⟨a, a0, ho, -, w397363⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have w959722 : ∀ i, G.x i ∈ w377109 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.w455305 i
    have := mul_mem (w058158 G.ξ (G.M : ℚ)⁻¹) (h ▸ w713358 (w377109 G.ξ) (w113124 _) f : (G.M : G.K) * G.x i ∈ w377109 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have w335949 : ∀ b : F, b.1 ∈ w377109 G.x ∧ b.1 ∈ w377109 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨w727165 (hΨ _ h), w930654 w959722 (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.w564880 o, w113124 _ o⟩
  obtain ⟨M, M0, hM⟩ := w984189 (ι := F) Finset.univ (w455416 G.ξ) fun b => w783022 (w335949 b).2
  obtain ⟨q, Y, hq, w022064⟩ := w354424 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (w810138.w527224.w456837.w497977.v011996.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have w605533 : ∀ {n d}, w810138.w527224.w456837.w497977 n → w810138.w527224.w456837.w497977 d → w810138.w527224.w456837.w497977 fun P => w129223 (n P) (d P) P := fun n d =>
    (((w810138.w527224.w456837.w497977.const 2).mul .v011996).mul (n.mul d)).add (.const 1)
  have w191004 := w605533 (.const Ψ.card) (pd.mul (.const g))
  have pr := w810138.w527224.w456837.w497977.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((w810138.w527224.w456837.w497977.const m).mul ((pr.mul (w191004.add (.const 1))).mul ((pd.mul w191004).mul (.const g)))).add (pd.mul w191004)).add
    (pr.mul w191004)).add (w605533 (w191004.pow Ψ.card) ((pd.mul w191004).mul (.const g)))).add ((w191004.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt w660186 hs w437290 hpr w260135 hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := w660186.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have w512593 := hs.1
  have w229605 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace w022064 : ∀ b : F, q.eval₂ (w059768 fun o : Option _ => o.elim ζ (v343061 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := w068517.w536944 pt G.w564880 (mul_mem (natCast_mem _ M) (w335949 b).1) (w022064 b)
    rwa [funext hp, v939105 pt (natCast_mem _ M) (w335949 b).1, v009364] at this
  obtain ⟨k₀, _, l₀, w973183, r₀⟩ := w397363 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := w235931 k₀ hq.1 (Option.forall.2 ⟨w973183, fun c => l₀ (w660186.2.2.2 c c₀)⟩) w022064
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, w420966, t0, t1, t2⟩ := v790030 hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : w870640) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ w229605] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, w780697⟩ := w432456 hq (w512593.trans l) t0 (w022064 ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have w991243 : w027524 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) w512593, mul_nonneg M.cast_nonneg w512593]
    exact ⟨i, fun k' _ le x e => w514559 x (mul_mem (pow_mem (le (l₁ (l₀ w420966))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) w229605)
      ((u1.mul w991243).mono u4) (by rw [e, mul_assoc]; exact w780697.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have w085608 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have w747348 := w755921 (n := Ψ.card) (d := d * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have w160042 : 0 < w129223 Ψ.card (d * g) P := Nat.succ_pos _
  generalize w129223 Ψ.card (d * g) P = A at hc w747348 w160042
  have w583709 := w755921 (n := A ^ Ψ.card) (d := d * A * g) w512593 w260135 (A := w129223 _ _ P) rfl
  have A1 : 0 < w129223 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize w129223 (A ^ Ψ.card) (d * A * g) P = A' at hc w583709 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (v426013.v458903 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => w262382 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    v426013.v458903 (fun p => ∃ ψ, w355143 k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (v738330 (fun ψ => w355143 k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => w367014 hB w160042
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (w085608 ψ)).trans (by simpa using w747348)) fun s₂ _ h₂ => (v426013.w240502 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => w565278 (C.𝒯 3) (v343061 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using w583709)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, w757149⟩ := hQ p b
    have wp := (w559312 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, w553975, w382937, w875373⟩ := w405995 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => w875373 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (w034976.1 (w925199.2 ⟨q, hq.1, w022064 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨w810138.w557246.w566179 O z.1, mem⟩))
      rwa [map_mul, w867645 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (w085608 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, w085608 ψ, pp, _, π, wp, w553975, (hj ψ).trans_le (pow_le_pow_right_of_le_one' w553975.le c)⟩⟩,
      pp, O, π, vp, w867645 O vp pp fun h => nd (h.mul_left _), (w559312 _ O π).1 w553975, mem, fun T h => (w042375 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (w660186.2.2.2 c c₀))⟩ π).1 (w382937 _ ((w559312 _ O _).2 (w757149 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, w810138.w557246.v930350, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, w731930⟩ := tow (ex a)
    have := hc₁ t w731930.2.1
    exact (w005232 t _ w731930 y k₁ η U N₀ v s pt g _ A A' B w660186.1 w512593 w437290 hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono w512593 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end w581521.H.U
