module

public import P.M65327
public import P.M23067
public import P.M16091
import P.M59365
import P.M67785
import P.M62551
import P.M74183
import P.M03621
import P.M22631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private def w864466 (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def w779059 (f : ℝ≥0 → ℝ≥0) (P : w189047) : w189047 := fun j k => f (P j k)

private theorem w852306 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : w189047) (h η : ℝ) :
    (w779059 f P).w321324 h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  simp only [w189047.w321324, w779059]; split_ifs <;> simp [hf]

private theorem w308058 {f : ℝ≥0 → ℝ≥0} (hf : w864466 f) {P : w189047} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.v364617 m k₀ k₁) : (w779059 f P).v364617 m k₀ k₁ := by
  obtain ⟨w029106, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k w713276 => hs j k fun h0 => w713276 ?_⟩
  · simp [w779059, hz j k hj, w029106]
  · simp [w779059, h0, w029106]

private theorem w220048 (θ : ℝ≥0) : w864466 fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem w736820 (θ : ℝ≥0) : w864466 fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem w150670 : w864466 fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem w743012 {g : ℝ≥0 → ℝ≥0} (hg : w864466 g) :
    w864466 fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def w268573 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem w946043 (x : ℝ) : 0 < w268573 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem w826707 (x : ℝ) : Real.exp x ≤ w268573 x := Nat.le_ceil _

private theorem w551763 (x : ℝ) : x ≤ Real.log (w268573 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast w946043 x)]
  exact w826707 x

private theorem w859469 {x : ℝ} (hx : 0 ≤ x) : (w268573 x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((w268573 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem w315183 {x : ℝ} (hx : 0 ≤ x) : Real.log (w268573 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast w946043 x)]
  exact w859469 hx

private theorem w955419 {w : w883580.w178017} {sc : w816080} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : w551197 w sc n a) : (cast (congrArg (w551197 w sc n) e) ζ).tow889322 = ζ.tow889322 := by
  subst e; rfl

private theorem w257699 {w : w883580.w178017} {sc : w816080} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : w551197 w sc n a) (hζ : w648824.w464626 ζ) :
    w648824.w464626 (cast (congrArg (w551197 w sc n) e) ζ) := by
  subst e; exact hζ

private theorem w158683 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, w889322 w (ZMod (Sum.elim q q' s)))
    (X : w131897 → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : w369767 X) :
    (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _)
      (w889322.box (w889322.v361912 fun α => F (Sum.inl α)) (w889322.v361912 fun α => F (Sum.inr α)))).Y X =
        (w889322.v361912 F).Y X := by
  obtain ⟨w512847, w418712⟩ := w834876.1 (show w369767 fun ω s => X ω s from hX)
  have w254376 : ∀ s, w521195 ((F s).Y fun o => X o s) ∧ v050344 (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨w755866 w.A.prod ((F s).mean _ (w512847 s)), (F s).fix _ (w512847 s)⟩
  obtain ⟨K, hK, hxK, -⟩ := w525773 w418712 w254376
  exact (w534608 hK hxK).symm

theorem w320875 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η (Sum.elim (w391350 θ P) (w161837 θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * w480636) (ε + o₁ sc),
        s'.y = w648824.w406929 θ q' s.y ∧ ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (Sum.elim (w391350 θ P) (w161837 θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 θ q' _ hT _ hS hP w100591 hz w922698 hcz hr hR
    w569872 hD w908310 w971163 _ w015004 w456335 w663229 w985840 w379563 hσ1 hRS s
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w154330 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    have := Real.exp_one_lt_d9
    have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have w747106 : (10 : ℝ) ≤ sc.T := w754179.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := w971163; push_cast at this; linarith
  have w345045 : (θ : ℝ) ≤ 1 := by exact_mod_cast w663229
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) w922698) hcz
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have w693152 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have w142431 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [w908310 α]
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ w857782
    have := w985840 α
    nlinarith [w693152 α]
  have w539763 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [w693152 α]) (w402867 α)).trans (w142431 α)
  have w248707 : ∀ f, w864466 f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.w514595 sc n fun j μ => f ((P α).w321324 h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← w852306 hf.1 (P α) h η]; exact (hS _ (w308058 hf (hP α))).1 n h1 h2
  have w049990 : ∀ f, w864466 f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : w551197 w sc n (fun j μ => f ((P α).w321324 h η j μ)), w648824.w464626 ζ := by
    intro f hf α n _ h1 h2
    rw [← w852306 hf.1 (P α) h η]; exact (hS _ (w308058 hf (hP α))).2 n h1 h2
  have w672386 : ∀ α, ∃ ζ : w551197 w sc (q α) ((w391350 θ P α).w321324 h η), w648824.w464626 ζ :=
    fun α => (hS _ (w308058 (w220048 θ) (hP α))).2 (q α) (w100591 α) (w142431 α)
  have hcc : ∀ α, ∃ ζ : w551197 w sc (q' α) ((w161837 θ P α).w321324 h η), w648824.w464626 ζ :=
    fun α => (hS _ (w308058 (w736820 θ) (hP α))).2 (q' α) (w379563 α) (w539763 α)
  choose w872185 w124710 using w672386
  choose w679713 w745958 using hcc
  have w337014 : ∀ α, (w391350 θ P α).w321324 h η = fun j μ => min ((P α).w321324 h η j μ) θ :=
    fun α => w852306 (f := fun x => min x θ) (by simp) (P α) h η
  have w483964 : ∀ α, (w161837 θ P α).w321324 h η = fun j μ => (P α).w321324 h η j μ - θ :=
    fun α => w852306 (f := fun x => x - θ) (by simp) (P α) h η
  let w724875 : ∀ s : σ ⊕ σ, w551197 w sc (Sum.elim q q' s) ((Sum.elim (w391350 θ P) (w161837 θ P) s).w321324 h η) :=
    fun s => Sum.rec (motive := fun s =>
      w551197 w sc (Sum.elim q q' s) ((Sum.elim (w391350 θ P) (w161837 θ P) s).w321324 h η)) w872185 w679713 s
  have w718756 : ∀ s, w648824.w464626 (w724875 s) := fun s =>
    Sum.rec (motive := fun s => w648824.w464626 (w724875 s)) w124710 w745958 s
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have w646646 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (w094685 α)) (by linarith))
  have w927017 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [w908310 α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨w553413, hQf⟩ : ∃ w553413 : σ → ℕ, ∀ α, w553413 α = w268573 (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨w090999, w415064⟩ : ∃ w090999 : σ → ℕ, ∀ α, w090999 α = w268573 (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (w553413 α) := fun α => ⟨by rw [hQf]; exact (w946043 _).ne'⟩
  have : ∀ α, NeZero (w090999 α) := fun α => ⟨by rw [w415064]; exact (w946043 _).ne'⟩
  have w957931 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log w404670]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ w553413 α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [w094685 α]), w957931]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ w268573 (M α) := w826707 _
  have w653440 : ∀ α, M α ≤ Real.log (w553413 α) := fun α => by rw [hQf]; exact w551763 _
  have w927484 : ∀ α, Real.log (w553413 α) ≤ M α + 1 := fun α => by rw [hQf]; exact w315183 (w646646 α)
  have hQ₂ : ∀ α, (w553413 α : ℝ) * sc.T ^ 10 ≤ w090999 α := fun α => by
    rw [hQf, w415064]
    calc (w268573 (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [w957931]; exact mul_le_mul_of_nonneg_right (w859469 (w646646 α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ w268573 (M α + 10 * Real.log sc.T + 1) := w826707 _
  have w406554 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (w090999 α) := fun α => by
    rw [w415064]; exact w551763 _
  have w817944 : ∀ α, Real.log (w090999 α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [w415064]
    have := w315183 (x := M α + 10 * Real.log sc.T + 1) (by linarith [w646646 α])
    linarith
  have w328297 : ∀ α, lo ≤ Real.log (w553413 α) := fun α => (w927017 α).trans (w653440 α)
  have w109546 : ∀ α, Real.log (w553413 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [w927484 α, hMU α]
  have w900818 : ∀ α, lo ≤ Real.log (w090999 α) := fun α => by linarith [w927017 α, w406554 α]
  have w941211 : ∀ α, Real.log (w090999 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [w817944 α, hMU α]
  have w032394 : w648824.w729643 sc ≤ o₁ sc := by
    unfold w648824.w729643 o₁ w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ w648824.v670591; positivity
  choose w595952 w681382 using fun α => w049990 _ (w736820 θ) α (q α) (w100591 α) (w142431 α)
  choose w704485 w400598 using fun α => w049990 _ w150670 α (q α) (w100591 α) (w142431 α)
  choose w262807 w765011 using fun α =>
    w049990 _ (w743012 (w220048 θ)) α (q α) (w100591 α) (w142431 α)
  choose w772550 w809160 using fun α =>
    w049990 _ (w743012 (w736820 θ)) α (q α) (w100591 α) (w142431 α)
  have hn2 := w648824.w259314 (q := q) (q' := q') (Q := w553413) w456335 w663229 hT hcard s.ζ
    (fun α => cast (congrArg (w551197 w sc (q α)) (w337014 α)) (w872185 α))
    (fun α => cast (congrArg (w551197 w sc (q' α)) (w483964 α)) (w679713 α)) w595952 s.good
    (fun α => w257699 (w337014 α) (w872185 α) (w124710 α)) (fun α => w257699 (w483964 α) (w679713 α) (w745958 α)) w681382
    w704485 w262807 w772550 w400598 w765011 w809160 w985840 hQ (fun α => (w109546 α).trans w015004)
    (fun α => ⟨(hS _ (hP α)).1 (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w220048 θ) α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w736820 θ) α (w553413 α) (w328297 α) (w109546 α)⟩)
    (fun α => ⟨w248707 _ w150670 α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w743012 (w220048 θ)) α (w553413 α) (w328297 α) (w109546 α),
      w248707 _ (w743012 (w736820 θ)) α (w553413 α) (w328297 α) (w109546 α)⟩)
    w090999 hQ₂ (fun α => (w941211 α).trans w015004)
    (fun α => w248707 _ (w220048 θ) α (w090999 α) (w900818 α) (w941211 α))
  rw [show (w889322.v361912 fun α => (cast (congrArg (w551197 w sc (q α)) (w337014 α)) (w872185 α)).tow889322) =
      w889322.v361912 fun α => (w872185 α).tow889322 from congrArg w889322.v361912 (funext fun α => w955419 (w337014 α) (w872185 α)),
    show (w889322.v361912 fun α => (cast (congrArg (w551197 w sc (q' α)) (w483964 α)) (w679713 α)).tow889322) =
      w889322.v361912 fun α => (w679713 α).tow889322 from congrArg w889322.v361912 (funext fun α => w955419 (w483964 α) (w679713 α))] at hn2
  have w009678 : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have w886000 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have w752278 : w623087 (w648824.w406929 θ q' s.y) (w889322.v361912 fun s => (w724875 s).tow889322)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : w369767 fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      w723595 (w080701.w546029 _) X hX
    have a1 := w648824.w623087.w581646 θ (q' := q') s.w305471 _ heX
    have a2 := hn2 _ heX
    rw [← w158683 (q := q) (q' := q') (fun s => (w724875 s).tow889322) X hX]
    change dist ((w648824.w581646 θ q' s.y).Y _)
      ((w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w679713 α).tow889322)).Y _) ≤ _
    refine (dist_triangle _ ((w648824.w581646 θ q' (w889322.v361912 fun α => (s.ζ α).tow889322)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have w714305 : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have w890153 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [w009678]
    nlinarith [mul_le_mul_of_nonneg_right w032394 w890153, mul_nonneg (sub_nonneg.2 w886000) w714305,
      mul_nonneg (sub_nonneg.2 w886000) (mul_nonneg ho₁ w890153)]
  refine ⟨⟨w724875, w718756, w648824.w406929 θ q' s.y, ?_, w752278⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact w450190.w793097 hr w663229 w922698 hz w402867 w569872 hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, w858600 h η P α m μ ≤ 1 := by
      intro α j μ; simp only [w858600, w189047.w321324]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := w648824.w175054 hT hcard w015004 w663229 w456335 hp w985840 w908310 s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        w248707 _ (w220048 θ) α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w736820 θ) α (Q α) (hl α).1 (hl α).2,
        w248707 _ w150670 α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w743012 (w220048 θ)) α (Q α) (hl α).1 (hl α).2,
        w248707 _ (w743012 (w736820 θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => w049990 _ (w736820 θ) α (q' α) (w379563 α) (w539763 α)) hA
    have heq : w858600 h η (Sum.elim (w391350 θ P) (w161837 θ P)) =
        Sum.elim (fun α m μ => min (w858600 h η P α m μ) θ) fun α m μ => w858600 h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact w337014 α
      | inr α => exact w483964 α
    have w217572 : w648824.v670591 sc 4 ≤ o₁ sc := by
      unfold o₁ w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact v477383.w879698 (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end w920300.w502244
