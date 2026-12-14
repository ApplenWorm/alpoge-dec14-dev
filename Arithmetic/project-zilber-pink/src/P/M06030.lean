import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916

open w397618 (w534253 w340002 w954675)

section w110095
variable {T : w534253}

theorem w476497 {j : ℕ} {f : T.R} : T.v593690 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem w381034 (j : ℕ) : T.v593690 j 0 := w476497.2 fun s x => by simp

theorem w143751 : T.v593690 0 1 := w476497.2 fun s x => by simp

theorem w236030 (q : w340002) : T.v593690 0 (algebraMap w340002 T.R q) := w476497.2 fun s x => by simp

theorem w303835 {i j : ℕ} {f g : T.R} (hf : T.v593690 i f) (hg : T.v593690 j g) : T.v593690 (i + j) (f * g) :=
  w476497.2 fun s x => by rw [map_mul, map_mul, w476497.1 hf s x, w476497.1 hg s x, pow_add]; ring

theorem w821393 {j : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j g) : T.v593690 j (f + g) :=
  w476497.2 fun s x => by rw [map_add, map_add, w476497.1 hf s x, w476497.1 hg s x]; ring

theorem w875145 {j : ℕ} {f : T.R} (hf : T.v593690 j f) : T.v593690 j (-f) :=
  w476497.2 fun s x => by rw [map_neg, map_neg, w476497.1 hf s x]; ring

theorem w767941 {j : ℕ} {f : T.R} (hf : T.v593690 j f) (n : ℕ) : T.v593690 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (w143751 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact w303835 ih hf

theorem w320374 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn w340002 id ({f} : Set T.R) := (linearIndepOn_singleton_iff w340002).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem w313878 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem w723735 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.v593690 j f) (hg : ∀ i, T.v593690 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply w313878 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := w476497.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [w476497.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => w320374 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply w320374; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply w320374; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem w832761 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.v593690 j g) (w535100 : T.v593690 (l + j) (a * g)) : T.v593690 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.w779923 a
  have w579418 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi w425870
    have hm : c i * g = 0 := by
      apply w320374; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (w313878 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg w425870, zero_mul]
        · intro s hs
          have e1 := w476497.1 w535100 (Units.mk0 s hs) x
          have e2 := w476497.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have w694113 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [w476497.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := w694113
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi w425870 => w579418 i hi w425870)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => w579418 i hi (fun h => hl (h ▸ hi)))]
    exact w381034 l

theorem w087363 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f * g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem w832674 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f + g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem w069403 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) : -f ∈ T.v062926 A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem w593592 {A : Subgroup T.G} : (1 : T.R) ∈ T.v062926 A := fun γ _ => map_one _
theorem w189048 {A : Subgroup T.G} : (0 : T.R) ∈ T.v062926 A := fun γ _ => map_zero _
theorem w252957 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) (n : ℕ) : f ^ n ∈ T.v062926 A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem w280858 (f : T.R) : f ∈ T.v062926 ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem w079062 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem w866354 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, w832674 (w087363 hf hg') (w087363 hf' hg), g * g', w087363 hg hg',
    w821393 (w303835 w641150 w245804) (by rw [add_comm]; exact w303835 w652073 w375690), w303835 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem w289724 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', w087363 hf hf', g * g', w087363 hg hg', w303835 w641150 w652073, w303835 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem w448617 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  refine ⟨j, -f, w069403 hf, g, hg, w875145 w641150, w375690, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem w689366 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, w189048, 1, w593592, w381034 0, w143751, by simp, by simp, by simp⟩

theorem w354108 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, w593592, 1, w593592, w143751, w143751, by simp, by simp, by simp⟩

theorem w856175 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have w029106 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply w029106; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, w375690, w641150, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end w110095

def w445021 (T : w534253) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w289724 h h'⟩
  one_mem' := ⟨1, w354108⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w866354 h h'⟩
  zero_mem' := ⟨0, w689366⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, w448617 h⟩

theorem w422155 {T : w534253} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ w445021 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def w684941 (T : w534253) (A : Subgroup T.G) (x : T.X) : w445021 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := w079062 (Classical.choose_spec (w445021 T A x).one_mem) w354108
  map_mul' a b := w079062 (Classical.choose_spec (a * b).2) (w289724 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := w079062 (Classical.choose_spec (w445021 T A x).zero_mem) w689366
  map_add' a b := w079062 (Classical.choose_spec (a + b).2) (w866354 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem w038356 {T : w534253} {A : Subgroup T.G} {x : T.X} (a : w445021 T A x) : Val A x a.1 (w684941 T A x a) :=
  Classical.choose_spec a.2

theorem w256492 (T : w534253) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨w445021 T A x, w684941 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, w079062 (w038356 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact w038356 ⟨a, ha⟩
  · intro a ha; exact ⟨_, w856175 (w038356 a) ha⟩

def w884033 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem w915943 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w884033 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def w678517 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := w884033 T Ψ h
  map_one' := T.φ.injective (by rw [w915943, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [w915943, map_mul, map_mul, w915943, w915943])
  map_zero' := T.φ.injective (by rw [w915943, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [w915943, map_add, map_add, w915943, w915943])

theorem w914161 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w678517 T Ψ h s) = Ψ s := w915943 T Ψ h s

section w823181
variable {T : w534253}

def w972862 (T : w534253) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem w111601 (g : T.G) (r : T.R) : w972862 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem w336771 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem w821462 (g : T.G) (y : T.Ω) : w972862 T g (w972862 T g⁻¹ y) = y := by
  have : ((w972862 T g).toRingHom.comp (w972862 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [w111601, w111601, w336771]
  exact congrArg (fun ψ => ψ y) this

theorem w326834 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.w231077 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem w391402 {j : ℕ} {f : T.R} (g : T.G) (hf : T.v593690 j f) : T.v593690 j (T.ρ g f) :=
  w476497.2 fun s x => by rw [w326834, w326834, T.w067924, w476497.1 hf]

theorem w893418 (g : T.G) (a : T.F) : w972862 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.w101846 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.w101846 _).2 ⟨j, T.ρ g f, T.ρ g h, w391402 g hf, w391402 g hh, ?_⟩
  rw [ha, map_div₀, w111601, w111601]

def w689788 (T : w534253) (g : T.G) : T.F →+* T.F :=
  w678517 T ((w972862 T g).toRingHom.comp T.φ) (fun a => w893418 g a)

theorem w991337 (g : T.G) (a : T.F) : T.φ (w689788 T g a) = w972862 T g (T.φ a) :=
  w914161 T _ _ a

theorem w154786 (T : w534253) : ∀ g : T.G, ∃ π, w497977 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨w689788 T g⁻¹, fun a => w991337 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, w280858 _, T.ρ g h, w280858 _, w391402 g w641150, w391402 g w954294,
      by rwa [T.w231077], ?_, by rw [T.w231077, T.w231077]; exact hc⟩
    rw [w991337] at ha
    have := congrArg (w972862 T g) ha
    rwa [map_mul, w821462, w111601, w111601] at this
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, w280858 _, T.ρ g⁻¹ h, w280858 _, w391402 g⁻¹ w641150, w391402 g⁻¹ w954294,
      by rwa [w326834, inv_inv], ?_, by rw [w326834, w326834, inv_inv]; exact hc⟩
    rw [w991337, ← w111601, ← w111601, ← map_mul, ha]

theorem w581831 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem w775293 (m : T.w558391) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.w101846 _).2 ⟨1, m.z l, m.z i0, m.w617143 l, m.w617143 i0, rfl⟩

def w946646 (m : T.w558391) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (w775293 m i0 l))

theorem w962769 (m : T.w558391) (i0 l : m.κ) : T.φ (w946646 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (w775293 m i0 l))

theorem w019976 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem w777907 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [w019976]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem w366035 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, w777907 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [w777907 D (t j), w777907 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (w777907 D a).symm

theorem w503457 (m : T.w558391) (x : T.X) : ∃ c : w688233 m T.n, c.w231743 x := by
  obtain ⟨I, hI, -⟩ := m.w729444 x
  let t : Fin T.n → T.F := fun b => w946646 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => w962769 m (I 0) (I b.succ))
    rw [w534253.w907786, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨w962769 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [w019976]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem w917858 {K : Type} [Field K] (ψ : w340002 →+* K) (D : Derivation ℤ K K) (q : w340002) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have w378662 : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, w378662, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem w069273 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem w980603 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : w689788 T γ (w946646 m i0 l) = w946646 m i0 l :=
  T.φ.injective (by rw [w991337, w962769, map_div₀, w111601, w111601, w069273 m hγ, w069273 m hγ])

theorem w583459 (γ : T.G) (a : T.F) : w689788 T γ (w689788 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [w991337, w991337, w821462])

theorem w563374 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : w689788 T γ⁻¹ a = a) : w689788 T γ (d i a) = d i a := by
  have w912211 : ∀ b, w689788 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [w991337, ht, map_div₀, w111601, w111601, w069273 m (inv_mem hγ), w069273 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => w689788 T γ (d i (w689788 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show w689788 T γ (d i (w689788 T γ⁻¹ (a * b))) = a • w689788 T γ (d i (w689788 T γ⁻¹ b)) + b • w689788 T γ (d i (w689788 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, w583459, w583459,
        smul_eq_mul, smul_eq_mul])
  have w930505 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show w689788 T γ (d i (w689788 T γ⁻¹ (t b))) = _
    rw [w912211, hdt]
    split_ifs <;> simp
  have h := w366035 rfl t d hdt D' a
  simp only [w930505, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = w689788 T γ (d i a) := by show w689788 T γ (d i (w689788 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem w064376 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.v062926 m.Γ ∧ T.v593690 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (w946646 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := w946646 m (I 0) l with hu
  have w513829 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have w354342 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => w366035 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have w735900 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact w962769 m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, w354342 a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.w907786 (Function.update t i u) = T.w907786 t * (T.φ (d i u)) ^ T.k := by
    rw [w534253.w907786, w534253.w907786, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) w735900, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨w575353, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have w699663 : w575353 ∈ T.v062926 m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← w111601, hr0, map_mul, w111601, m.w353905 I γ hγ, ← w991337,
      w563374 m I t d ht hdt hγ i u (w980603 m (inv_mem hγ) (I 0) l)]
  have w895058 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply w513829
    have hj := m.jac I t ht
    rw [w534253.w907786, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨w630743, f1, g1, hf1, hg1, he1⟩ :=
    (T.w101846 _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply w895058; rw [he1, map_zero, div_zero]
  have w441903 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have w605446 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [w534253.w907786, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ w441903]
  have w691796 : T.v593690 (T.k * (T.n + 1) + 1) (m.J I) := by
    apply w832761 hg10 hg1
    rw [w605446, show T.k * (T.n + 1) + 1 + w630743 = 1 * (T.k * (T.n + 1)) + (1 + w630743) by ring]
    exact w303835 (w767941 (m.w617143 (I 0)) _) (w303835 T.w450665.2 hf1)
  have w557476 : T.v593690 (T.k * (T.n + 1) + 1) w575353 := by
    obtain ⟨w367541, f2, g2, hf2, hg2, w441559⟩ := (T.w101846 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases w377406 : g2 = 0
    · have h0 : w575353 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, w441559, w377406, map_zero, div_zero, mul_zero]
      rw [h0]; exact w381034 _
    · apply w832761 w377406 hg2
      have h1 : w575353 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, w441559, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 w377406)]
      rw [h1]; exact w303835 w691796 hf2
  exact ⟨w575353, w699663, w557476, by rw [hr0, mul_comm]⟩

theorem w606891 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w764013 (m : T.w558391) (x : T.X) (Q : MvPolynomial m.κ w340002) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem w883481 (m : T.w558391) {Q : MvPolynomial m.κ w340002} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.v593690 i (MvPolynomial.aeval m.z Q) := w476497.2 fun s x => by
  rw [w764013, w764013]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [w476497.1 (m.w617143 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, w606891 _ _ _ hQ]

def w626973 (T : w534253) : w340002 →+* T.F :=
  w678517 T (T.ι.comp (algebraMap w340002 T.R)) (fun q => (T.w101846 _).2 ⟨0, algebraMap w340002 T.R q, 1, w236030 q, w143751,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem w076480 (q : w340002) : T.φ (w626973 T q) = T.ι (algebraMap w340002 T.R q) := w914161 T _ _ q


end w823181

section w903210
variable {T : w534253}

theorem w985606 (m : T.w558391) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.v062926 m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.v062926 m.Γ) ∧
      m.v454453 c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := w340002) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose w028937 hPx using hrep
  have w776592 : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : w340002) ∈
      (RingHom.ker (MvPolynomial.aeval (R := w340002) m.z) ⊔ Ideal.span (Set.range w028937)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra w713276
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply w713276
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.w715738 w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (w028937 x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', w764013, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ w340002)), (T' : Set _) ⊆ Set.range w028937 ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := w340002) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ w340002) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : w340002)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := w776592 c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', w679150⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, w679150, hpq⟩
  choose! w484959 w268332 w236722 pc hpc qc hqc w164383 using hc
  let w639170 : Finset (MvPolynomial m.κ w340002) := m.χ.biUnion w268332
  have w795275 : ∀ t : w639170, ∃ x, w028937 x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact w236722 c hc htc
  choose w541791 hxt using w795275
  refine ⟨w639170.card, fun j => w541791 (w639170.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ w340002) (w639170 : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨w484959 c, fun j => MvPolynomial.aeval m.z (f (w639170.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := w340002) m.z) (w164383 c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold w534253.w558391.v454453
    rw [← h1, ← Finset.sum_coe_sort w639170, ← (w639170.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (w639170.equivFin.symm j).1 = u (w541791 (w639170.equivFin.symm j))
    rw [← hPx, hxt]

theorem w967373 (m : T.w558391) {n : ℕ} (a : v204123 m n) : a.u ∈ T.v062926 m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have w005232 : Subring.closure (algebraMap w340002 T.R '' (a.cs : Set w340002) ∪ Set.range m.z) ≤
      (Algebra.adjoin w340002 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin w340002 (Set.range m.z) := w005232 (hsub (Set.mem_insert _ _))
  have w513829 : m.J a.I ∈ Algebra.adjoin w340002 (Set.range m.z) := w005232 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin w340002 (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have w295639 : m.v454453 c ∈ Algebra.adjoin w340002 (Set.range m.z) := by
    unfold w534253.w558391.v454453; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) w513829) w295639) hu')

theorem w872372 (m : T.w558391) {n : ℕ} (a : v204123 m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (w333658 : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ w445021 T m.Γ x := by
  have w512847 := w581831 w333658
  have hfz : ∀ i, m.z i ∈ T.v062926 m.Γ := fun i γ hγ => w069273 m hγ i
  have w441784 : T.v593690 a.e (m.z (a.I 0) ^ a.e) := by have h := w767941 (m.w617143 (a.I 0)) a.e; rwa [one_mul] at h
  have w480907 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap w340002 T.R q)) '' (a.cs : Set w340002) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((w445021 T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.w101846 (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, w441784, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        w252957 (hfz _) _, a.u, w967373 m a, w441784, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (w581831 hx), map_pow]
    · exact Subring.mem_map.2 ⟨w626973 T q, ⟨T.ev x (algebraMap w340002 T.R q), 0, algebraMap w340002 T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, w593592, w236030 q, w143751, by simp,
        by rw [w076480, map_one, mul_one], by rw [map_one, mul_one]⟩, w076480 q⟩
    · exact Subring.mem_map.2 ⟨w946646 m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.w617143 i, m.w617143 _, w333658, by rw [w962769, div_mul_cancel₀ _ w512847], div_mul_cancel₀ _ w333658⟩,
        w962769 m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 w480907) h1)
  rwa [← T.φ.injective hbf]

theorem w790867 (m : T.w558391) {n : ℕ} (a : v204123 m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.w588642 x ε := by
  have w333658 : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have w748681 := w872372 m a x hx w333658
  exact ⟨(w684941 T m.Γ x).comp (Subring.inclusion w748681), hx, fun f => w038356 (Subring.inclusion w748681 f)⟩

theorem w053044 (m : T.w558391) {n : ℕ} (a : v204123 m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap w340002 T.R q)) '' (a.cs : Set w340002) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap w340002 T.R q)) '' (a.cs : Set w340002) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have w585424 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← w585424]
  exact hb

theorem w782058 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have w877342 : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let w326978 : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [w877342] at hr; exact hr)
  have w567088 : Function.Injective w326978 :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [w877342])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := w326978.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 w567088
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem w870239 (τ : w340002 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : w340002, σ (τ q) = q := by
  have hmem : ∀ q : w340002, τ q ∈ w340002 := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let w085608 : w340002 →+* w340002 :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : w340002 →ₐ[ℚ] w340002 := w085608.toRatAlgHom
  have hf : ∀ q, ((f q : w340002) : ℂ) = τ q := fun q => rfl
  let τ' : w340002 ≃ₐ[ℚ] w340002 := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis w340002 ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let w873201 : Algebra.adjoin w340002 (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin w340002 (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ w873201, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin w340002 (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap w340002 (Algebra.adjoin w340002 (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : w873201 (algebraMap w340002 _ (τ' q)) = algebraMap w340002 (Algebra.adjoin w340002 (Set.range ((↑) : s → ℂ))) q := by
    simp only [w873201, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem w699326 (m : T.w558391) {j : ℕ} {f : T.R} (hf : f ∈ T.v062926 m.Γ) (w641150 : T.v593690 j f) :
    ∃ P : MvPolynomial m.κ w340002, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := w340002) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := w723735 w641150 (fun i => w883481 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def w295754 (m : T.w558391) (i0 : m.κ) : MvPolynomial m.κ w340002 →+* T.F :=
  MvPolynomial.eval₂Hom (w626973 T) (fun l => w946646 m i0 l)

theorem w365038 (m : T.w558391) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ w340002}
    (hP : P.IsHomogeneous j) : T.φ (w295754 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (w626973 T) = T.ι.comp (algebraMap w340002 T.R) := RingHom.ext fun q => w076480 q
  have hu' : (T.φ ∘ fun l => w946646 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, w962769, div_eq_inv_mul]
  rw [w295754, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', w606891 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem w806183 {F : Type} [Field F] (w430135 : w340002 →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : w340002, IsIntegral ℤ q → ∃ s, ι s = w430135 q ∧ θ s = q := by
  classical
  let C : Set F := w430135 '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have w586385 : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (w430135 q) := hq.map w430135.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin w586385
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := w782058 (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ w340002
  have hO : ∀ q : O, w430135 (algebraMap O w340002 q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let w269957 : O →+* S0 := (w430135.comp (algebraMap O w340002)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp w269957
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ w340002 := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := w340002)).mpr inferInstance
  haveI : IsFractionRing O w340002 := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := w340002)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : w340002 →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := w870239 τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨w430135 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O w340002 ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨w430135 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem w440635 : Algebra.IsAlgebraic ℤ w340002 :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := w340002)).mpr inferInstance

theorem w408461 {F S : Type} [Field F] [CommRing S] (w430135 : w340002 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : w340002, IsIntegral ℤ q → ∃ s, ι s = w430135 q ∧ θ s = q)
    (q : w340002) (s : S) (hs : ι s = w430135 q) : θ s = q := by
  haveI := w440635
  obtain ⟨y, hy, w415551⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', w425588⟩ := hint _ w415551
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, w425588, zsmul_eq_mul] at h2
  have h3 : (((y : w340002) * q : w340002) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem w467603 {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (w430135 : w340002 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : w340002, IsIntegral ℤ q → ∃ s, ι s = w430135 q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ w340002) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ w430135 (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := w440635
  obtain ⟨N, hN, w451192⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf w190396 w218015 using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := w451192 _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, w190396 _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := w451192 _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : w340002) : ℂ) = (N : ℂ) * algebraMap w340002 ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, w218015 _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem w399093 (m : T.w558391) {n : ℕ} (a : v204123 m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap w340002 T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have w480907 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap w340002 T.R q)) '' (a.cs : Set w340002) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 w480907) h1)
  have w585424 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← w585424]
  exact hb

theorem w266943 (m : T.w558391) {n : ℕ} (a : v204123 m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.w588642 x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, w421886, w671225, hint⟩ := w806183 (w626973 T) a.A ε
  have hcst := w408461 (w626973 T) ι θ hι hint
  obtain ⟨w219420, c, hc, u', hu, hsub⟩ := a.hu
  have w275395 : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have w512847 : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 w275395
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, w946646 m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (w962769 m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨w946646 m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have w382336 : (ι ∘ uS) = fun l => w946646 m (a.I 0) l := funext fun l => w421886 _
  have w107972 : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * w295754 m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := w467603 (w626973 T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, w382336]; rfl, h2⟩
  have w579418 : ∀ P, w295754 m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := w107972 P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := w723735 (w381034 0)
      (fun i => w883481 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => w579418 _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [w365038 m (a.I 0) w512847 (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨w086616, hPe, w434592⟩ := w699326 m (w967373 m a) w219420
  obtain ⟨V, w320070, w710204⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have w517667 : V * w295754 m (a.I 0) w086616 = 1 := T.φ.injective (by
    rw [map_mul, w710204, w365038 m (a.I 0) w512847 hPe, w434592, map_one]
    field_simp)
  have w660860 : θ (j ⟨V, w320070⟩) * MvPolynomial.aeval W w086616 = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := w107972 w086616
    have h3 : ι (j ⟨V, w320070⟩ * s) = ι (N : S) := by
      rw [map_mul, w421886, h1, map_intCast]
      show V * ((N : T.F) * w295754 m (a.I 0) w086616) = N
      rw [mul_left_comm, w517667, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have w276073 : MvPolynomial.aeval W w086616 ≠ 0 := right_ne_zero_of_mul_eq_one w660860
  have w005232 : Subring.closure (algebraMap w340002 T.R '' (a.cs : Set w340002) ∪ Set.range m.z) ≤
      (Algebra.adjoin w340002 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have w724196 : ∀ y ∈ Algebra.adjoin w340002 (Set.range m.z), ∃ Q : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨w413276, w146387⟩ := w724196 _ (w005232 (hsub (Set.mem_insert _ _)))
  obtain ⟨w565278, w376242⟩ := w724196 _ (w005232 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have w577635 : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * w565278 * MvPolynomial.monomial c 1 * w413276) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, w146387, w376242, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have w121004 : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * w565278 * MvPolynomial.monomial c 1 * w413276) =
      MvPolynomial.aeval W w086616 := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * w565278 * MvPolynomial.monomial c 1 * w413276 - w086616)
      (by rw [map_sub, w577635, w434592, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have w295639 : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := w121004 ▸ w276073
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.w715738 W).2 ⟨⟨c, hc, w295639⟩, hrel⟩
  have w436164 : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [w764013, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← w434592, w436164]; exact w276073
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have w547309 : W (a.I 0) = 1 := by
    have h1 : w946646 m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [w962769, div_self w512847, map_one])
    have h2 : (⟨w946646 m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, w547309]
  have w333658 : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have w748681 := w872372 m a x hxu w333658
  have hfz : ∀ i, m.z i ∈ T.v062926 m.Γ := fun i γ hγ => w069273 m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((w684941 T m.Γ x).comp (Subring.inclusion w748681)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => w079062 (w038356 (Subring.inclusion w748681 b)) hb
  have heq : (w684941 T m.Γ x).comp (Subring.inclusion w748681) = σ.toRingHom.comp ε := by
    refine w399093 m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have w632953 : b = ⟨V, w320070⟩ := Subtype.ext (T.φ.injective (hb.trans w710204.symm))
      have w441784 : T.v593690 a.e (m.z (a.I 0) ^ a.e) := by have h := w767941 (m.w617143 (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, w252957 (hfz _) _, a.u, w967373 m a, w441784, w219420, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← w671225, w632953, ← w434592, w436164, w660860, map_pow, hx0, one_pow]
    · have hbq : b.1 = w626973 T q := T.φ.injective (hb.trans (w076480 q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [w421886]; exact hbq)
      refine ⟨0, algebraMap w340002 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, w593592, w236030 q, w143751,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← w671225, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨w946646 m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (w962769 m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.w617143 i, m.w617143 _, w333658, by rw [hb, div_mul_cancel₀ _ w512847], ?_⟩
      rw [← w671225, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact w038356 (Subring.inclusion w748681 f)

end w903210

theorem w514857 : w188430 := fun T m n =>
  ⟨fun a => ⟨w053044 m a, w790867 m a, fun hu0 ε => w266943 m a hu0 ε⟩, fun u hu => w985606 m u hu⟩

end w581521.w704916
