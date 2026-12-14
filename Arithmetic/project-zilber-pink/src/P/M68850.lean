import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916

open w397618 (w534253 w340002 w954675)

section w087619
variable {T : w534253}

theorem w197550 {j : ℕ} {f : T.R} : T.v593690 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem w759377 (j : ℕ) : T.v593690 j 0 := w197550.2 fun s x => by simp

theorem w445786 : T.v593690 0 1 := w197550.2 fun s x => by simp

theorem w895001 (q : w340002) : T.v593690 0 (algebraMap w340002 T.R q) := w197550.2 fun s x => by simp

theorem w466728 {i j : ℕ} {f g : T.R} (hf : T.v593690 i f) (hg : T.v593690 j g) : T.v593690 (i + j) (f * g) :=
  w197550.2 fun s x => by rw [map_mul, map_mul, w197550.1 hf s x, w197550.1 hg s x, pow_add]; ring

theorem w427221 {j : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j g) : T.v593690 j (f + g) :=
  w197550.2 fun s x => by rw [map_add, map_add, w197550.1 hf s x, w197550.1 hg s x]; ring

theorem w098236 {j : ℕ} {f : T.R} (hf : T.v593690 j f) : T.v593690 j (-f) :=
  w197550.2 fun s x => by rw [map_neg, map_neg, w197550.1 hf s x]; ring

theorem w193000 {j : ℕ} {f : T.R} (hf : T.v593690 j f) (n : ℕ) : T.v593690 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (w445786 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact w466728 ih hf

theorem w700011 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn w340002 id ({f} : Set T.R) := (linearIndepOn_singleton_iff w340002).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem w093576 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem w169096 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.v593690 j f) (hg : ∀ i, T.v593690 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply w093576 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := w197550.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [w197550.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => w700011 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply w700011; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply w700011; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem w934793 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.v593690 j g) (w535100 : T.v593690 (l + j) (a * g)) : T.v593690 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.w779923 a
  have w579418 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi w425870
    have hm : c i * g = 0 := by
      apply w700011; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (w093576 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg w425870, zero_mul]
        · intro s hs
          have e1 := w197550.1 w535100 (Units.mk0 s hs) x
          have e2 := w197550.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have w694113 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [w197550.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := w694113
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi w425870 => w579418 i hi w425870)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => w579418 i hi (fun h => hl (h ▸ hi)))]
    exact w759377 l

theorem w240558 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f * g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem w466491 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f + g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem w156881 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) : -f ∈ T.v062926 A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem w537094 {A : Subgroup T.G} : (1 : T.R) ∈ T.v062926 A := fun γ _ => map_one _
theorem w611926 {A : Subgroup T.G} : (0 : T.R) ∈ T.v062926 A := fun γ _ => map_zero _
theorem w023302 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) (n : ℕ) : f ^ n ∈ T.v062926 A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem w639665 (f : T.R) : f ∈ T.v062926 ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem w415272 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem w025700 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, w466491 (w240558 hf hg') (w240558 hf' hg), g * g', w240558 hg hg',
    w427221 (w466728 w641150 w245804) (by rw [add_comm]; exact w466728 w652073 w375690), w466728 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem w110081 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', w240558 hf hf', g * g', w240558 hg hg', w466728 w641150 w652073, w466728 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem w563573 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  refine ⟨j, -f, w156881 hf, g, hg, w098236 w641150, w375690, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem w122873 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, w611926, 1, w537094, w759377 0, w445786, by simp, by simp, by simp⟩

theorem w156688 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, w537094, 1, w537094, w445786, w445786, by simp, by simp, by simp⟩

theorem w268678 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have w029106 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply w029106; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, w375690, w641150, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end w087619

def w140278 (T : w534253) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w110081 h h'⟩
  one_mem' := ⟨1, w156688⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w025700 h h'⟩
  zero_mem' := ⟨0, w122873⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, w563573 h⟩

theorem w728748 {T : w534253} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ w140278 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def w830891 (T : w534253) (A : Subgroup T.G) (x : T.X) : w140278 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := w415272 (Classical.choose_spec (w140278 T A x).one_mem) w156688
  map_mul' a b := w415272 (Classical.choose_spec (a * b).2) (w110081 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := w415272 (Classical.choose_spec (w140278 T A x).zero_mem) w122873
  map_add' a b := w415272 (Classical.choose_spec (a + b).2) (w025700 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem w627368 {T : w534253} {A : Subgroup T.G} {x : T.X} (a : w140278 T A x) : Val A x a.1 (w830891 T A x a) :=
  Classical.choose_spec a.2

theorem w394715 (T : w534253) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨w140278 T A x, w830891 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, w415272 (w627368 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact w627368 ⟨a, ha⟩
  · intro a ha; exact ⟨_, w268678 (w627368 a) ha⟩

def w583781 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem w975704 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w583781 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def w980149 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := w583781 T Ψ h
  map_one' := T.φ.injective (by rw [w975704, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [w975704, map_mul, map_mul, w975704, w975704])
  map_zero' := T.φ.injective (by rw [w975704, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [w975704, map_add, map_add, w975704, w975704])

theorem w219595 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w980149 T Ψ h s) = Ψ s := w975704 T Ψ h s

section w350985
variable {T : w534253}

def w236611 (T : w534253) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem w728735 (g : T.G) (r : T.R) : w236611 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem w956356 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem w631673 (g : T.G) (y : T.Ω) : w236611 T g (w236611 T g⁻¹ y) = y := by
  have : ((w236611 T g).toRingHom.comp (w236611 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [w728735, w728735, w956356]
  exact congrArg (fun ψ => ψ y) this

theorem w183613 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.w231077 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem w257425 {j : ℕ} {f : T.R} (g : T.G) (hf : T.v593690 j f) : T.v593690 j (T.ρ g f) :=
  w197550.2 fun s x => by rw [w183613, w183613, T.w067924, w197550.1 hf]

theorem w731398 (g : T.G) (a : T.F) : w236611 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.w101846 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.w101846 _).2 ⟨j, T.ρ g f, T.ρ g h, w257425 g hf, w257425 g hh, ?_⟩
  rw [ha, map_div₀, w728735, w728735]

def w398157 (T : w534253) (g : T.G) : T.F →+* T.F :=
  w980149 T ((w236611 T g).toRingHom.comp T.φ) (fun a => w731398 g a)

theorem w596222 (g : T.G) (a : T.F) : T.φ (w398157 T g a) = w236611 T g (T.φ a) :=
  w219595 T _ _ a

theorem w208556 (T : w534253) : ∀ g : T.G, ∃ π, w497977 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨w398157 T g⁻¹, fun a => w596222 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, w639665 _, T.ρ g h, w639665 _, w257425 g w641150, w257425 g w954294,
      by rwa [T.w231077], ?_, by rw [T.w231077, T.w231077]; exact hc⟩
    rw [w596222] at ha
    have := congrArg (w236611 T g) ha
    rwa [map_mul, w631673, w728735, w728735] at this
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, w639665 _, T.ρ g⁻¹ h, w639665 _, w257425 g⁻¹ w641150, w257425 g⁻¹ w954294,
      by rwa [w183613, inv_inv], ?_, by rw [w183613, w183613, inv_inv]; exact hc⟩
    rw [w596222, ← w728735, ← w728735, ← map_mul, ha]

theorem w990099 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem w871727 (m : T.w558391) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.w101846 _).2 ⟨1, m.z l, m.z i0, m.w617143 l, m.w617143 i0, rfl⟩

def w901042 (m : T.w558391) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (w871727 m i0 l))

theorem w327949 (m : T.w558391) (i0 l : m.κ) : T.φ (w901042 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (w871727 m i0 l))

theorem w119204 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem w704188 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [w119204]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem w424801 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, w704188 (d i) (t b)]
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
        rw [w704188 D (t j), w704188 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (w704188 D a).symm

theorem w898483 (m : T.w558391) (x : T.X) : ∃ c : w688233 m T.n, c.w231743 x := by
  obtain ⟨I, hI, -⟩ := m.w729444 x
  let t : Fin T.n → T.F := fun b => w901042 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => w327949 m (I 0) (I b.succ))
    rw [w534253.w907786, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨w327949 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [w119204]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem w089470 {K : Type} [Field K] (ψ : w340002 →+* K) (D : Derivation ℤ K K) (q : w340002) : D (ψ q) = 0 := by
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

theorem w612568 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem w986144 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : w398157 T γ (w901042 m i0 l) = w901042 m i0 l :=
  T.φ.injective (by rw [w596222, w327949, map_div₀, w728735, w728735, w612568 m hγ, w612568 m hγ])

theorem w507930 (γ : T.G) (a : T.F) : w398157 T γ (w398157 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [w596222, w596222, w631673])

theorem w303076 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : w398157 T γ⁻¹ a = a) : w398157 T γ (d i a) = d i a := by
  have w912211 : ∀ b, w398157 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [w596222, ht, map_div₀, w728735, w728735, w612568 m (inv_mem hγ), w612568 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => w398157 T γ (d i (w398157 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show w398157 T γ (d i (w398157 T γ⁻¹ (a * b))) = a • w398157 T γ (d i (w398157 T γ⁻¹ b)) + b • w398157 T γ (d i (w398157 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, w507930, w507930,
        smul_eq_mul, smul_eq_mul])
  have w930505 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show w398157 T γ (d i (w398157 T γ⁻¹ (t b))) = _
    rw [w912211, hdt]
    split_ifs <;> simp
  have h := w424801 rfl t d hdt D' a
  simp only [w930505, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = w398157 T γ (d i a) := by show w398157 T γ (d i (w398157 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem w752265 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (w901042 m (I 0) l) ∈ w140278 T m.Γ x := by
  set u := w901042 m (I 0) l with hu
  have w513829 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have w354342 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => w424801 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have w735900 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact w327949 m (I 0) l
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
    rw [← w728735, hr0, map_mul, w728735, m.w353905 I γ hγ, ← w596222,
      w303076 m I t d ht hdt hγ i u (w986144 m (inv_mem hγ) (I 0) l)]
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
    apply w934793 hg10 hg1
    rw [w605446, show T.k * (T.n + 1) + 1 + w630743 = 1 * (T.k * (T.n + 1)) + (1 + w630743) by ring]
    exact w466728 (w193000 (m.w617143 (I 0)) _) (w466728 T.w450665.2 hf1)
  have w557476 : T.v593690 (T.k * (T.n + 1) + 1) w575353 := by
    obtain ⟨w367541, f2, g2, hf2, hg2, w441559⟩ := (T.w101846 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases w377406 : g2 = 0
    · have h0 : w575353 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, w441559, w377406, map_zero, div_zero, mul_zero]
      rw [h0]; exact w759377 _
    · apply w934793 w377406 hg2
      have h1 : w575353 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, w441559, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 w377406)]
      rw [h1]; exact w466728 w691796 hf2
  exact ⟨T.ev x w575353 / T.ev x (m.J I), T.k * (T.n + 1) + 1, w575353, w699663, m.J I, m.w353905 I, w557476, w691796, w513829,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ w513829⟩

theorem w143065 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w306219 (m : T.w558391) (x : T.X) (Q : MvPolynomial m.κ w340002) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem w032366 (m : T.w558391) {Q : MvPolynomial m.κ w340002} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.v593690 i (MvPolynomial.aeval m.z Q) := w197550.2 fun s x => by
  rw [w306219, w306219]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [w197550.1 (m.w617143 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, w143065 _ _ _ hQ]

def w286230 (T : w534253) : w340002 →+* T.F :=
  w980149 T (T.ι.comp (algebraMap w340002 T.R)) (fun q => (T.w101846 _).2 ⟨0, algebraMap w340002 T.R q, 1, w895001 q, w445786,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem w285644 (q : w340002) : T.φ (w286230 T q) = T.ι (algebraMap w340002 T.R q) := w219595 T _ _ q

theorem w641515 (m : T.w558391) {n : ℕ} (c : w688233 m n) (x : T.X) (hx : c.w231743 x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have w038255 : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have w333658 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have w467445 : T.ι (m.z (I 0)) ≠ 0 := w990099 w333658
  have w057925 : ∀ l, m.z l ∈ T.v062926 m.Γ := fun l γ hγ => w612568 m hγ l
  have hu : ∀ l, w901042 m (I 0) l ∈ w140278 T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, w057925 l, m.z (I 0), w057925 _, m.w617143 l, m.w617143 _, w333658,
      by rw [w327949, div_mul_cancel₀ _ w467445], div_mul_cancel₀ _ w333658⟩
  have w672386 : ∀ q, w286230 T q ∈ w140278 T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap w340002 T.R q), 0, algebraMap w340002 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, w537094,
      w895001 q, w445786, by simp, by rw [w285644, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ w340002, MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) P ∈ w140278 T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) P) ∈ w140278 T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, w089470 (w286230 T) (d i) q]
      exact ⟨w672386 q, (w140278 T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(w140278 T m.Γ x).add_mem hp.1 hq.1, (w140278 T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(w140278 T m.Γ x).mul_mem hp.1 (hu l), (w140278 T m.Γ x).add_mem
        ((w140278 T m.Γ x).mul_mem hp.1 (w752265 m I t d w038255 hdt x hx' i l)) ((w140278 T m.Γ x).mul_mem (hu l) hp.2)⟩
  have w107109 : ∀ {j : ℕ} {f : T.R}, f ∈ T.v062926 m.Γ → T.v593690 j f → ∃ P : MvPolynomial m.κ w340002,
      T.φ (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf w641150
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := w340002) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := w169096 w641150 (fun i => w032366 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have w316654 : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (w286230 T) = T.ι.comp (algebraMap w340002 T.R) := RingHom.ext fun q => w285644 q
    have hu' : (T.φ ∘ fun l => w901042 m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, w327949, div_eq_inv_mul]
    rw [w316654, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      w143065 _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ w467445)]
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := w107109 hf w641150
  obtain ⟨Q, hQ⟩ := w107109 hg w375690
  have w938843 : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ w333658
  have w327008 : Val m.Γ x (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, w023302 (w057925 _) j, w375690, by have h := w193000 (m.w617143 (I 0)) j; rwa [one_mul] at h, w938843,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ w938843⟩
  have w759951 : MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q ≠ 0 := by
    intro h0; apply w990099 hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q)⁻¹ ∈ w140278 T m.Γ x :=
    ⟨_, w268678 w327008 (div_ne_zero hgx w938843)⟩
  have ha_mem : a ∈ w140278 T m.Γ x := ⟨z, j, f, hf, g, hg, w641150, w375690, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q =
      MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j w467445)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (w286230 T) (fun l => w901042 m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ w759951]
    linear_combination h
  show d i a ∈ w140278 T m.Γ x
  rw [hda]
  exact (w140278 T m.Γ x).mul_mem ((w140278 T m.Γ x).sub_mem (hψ P).2 ((w140278 T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end w350985

theorem w633122 : w026662 := by
  intro T
  refine ⟨w394715 T, w208556 T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => w641515 m c x hx i a z ha⟩⟩⟩
  · subst hn; exact w898483 m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact w424801 rfl t d (fun i b => (ht b).2 i) D a

end w581521.w704916
