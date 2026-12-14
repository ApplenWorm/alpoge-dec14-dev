import Mathlib
import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916

open w397618 (w534253 w340002 w954675)

section w885685
variable {T : w534253}

theorem w843279 {j : ℕ} {f : T.R} : T.v593690 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem w447153 (j : ℕ) : T.v593690 j 0 := w843279.2 fun s x => by simp

theorem w665259 : T.v593690 0 1 := w843279.2 fun s x => by simp

theorem w866585 (q : w340002) : T.v593690 0 (algebraMap w340002 T.R q) := w843279.2 fun s x => by simp

theorem w280750 {i j : ℕ} {f g : T.R} (hf : T.v593690 i f) (hg : T.v593690 j g) : T.v593690 (i + j) (f * g) :=
  w843279.2 fun s x => by rw [map_mul, map_mul, w843279.1 hf s x, w843279.1 hg s x, pow_add]; ring

theorem w227421 {j : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j g) : T.v593690 j (f + g) :=
  w843279.2 fun s x => by rw [map_add, map_add, w843279.1 hf s x, w843279.1 hg s x]; ring

theorem w376421 {j : ℕ} {f : T.R} (hf : T.v593690 j f) : T.v593690 j (-f) :=
  w843279.2 fun s x => by rw [map_neg, map_neg, w843279.1 hf s x]; ring

theorem w519812 {j : ℕ} {f : T.R} (hf : T.v593690 j f) (n : ℕ) : T.v593690 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (w665259 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact w280750 ih hf

theorem w789937 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn w340002 id ({f} : Set T.R) := (linearIndepOn_singleton_iff w340002).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem w340151 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem w154490 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.v593690 j f) (hg : ∀ i, T.v593690 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply w340151 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := w843279.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [w843279.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => w789937 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply w789937; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply w789937; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem w027647 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.v593690 j g) (w535100 : T.v593690 (l + j) (a * g)) : T.v593690 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.w779923 a
  have w579418 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi w425870
    have hm : c i * g = 0 := by
      apply w789937; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (w340151 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg w425870, zero_mul]
        · intro s hs
          have e1 := w843279.1 w535100 (Units.mk0 s hs) x
          have e2 := w843279.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have w694113 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [w843279.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := w694113
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi w425870 => w579418 i hi w425870)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => w579418 i hi (fun h => hl (h ▸ hi)))]
    exact w447153 l

theorem w068732 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f * g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem w988585 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.v062926 A) (hg : g ∈ T.v062926 A) : f + g ∈ T.v062926 A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem w238103 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) : -f ∈ T.v062926 A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem w522008 {A : Subgroup T.G} : (1 : T.R) ∈ T.v062926 A := fun γ _ => map_one _
theorem w828478 {A : Subgroup T.G} : (0 : T.R) ∈ T.v062926 A := fun γ _ => map_zero _
theorem w972192 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.v062926 A) (n : ℕ) : f ^ n ∈ T.v062926 A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem w158131 (f : T.R) : f ∈ T.v062926 ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem w290721 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem w551461 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, w988585 (w068732 hf hg') (w068732 hf' hg), g * g', w068732 hg hg',
    w227421 (w280750 w641150 w245804) (by rw [add_comm]; exact w280750 w652073 w375690), w280750 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem w798702 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', w652073, w245804, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', w068732 hf hf', g * g', w068732 hg hg', w280750 w641150 w652073, w280750 w375690 w245804,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem w139623 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  refine ⟨j, -f, w238103 hf, g, hg, w376421 w641150, w375690, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem w964851 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, w828478, 1, w522008, w447153 0, w665259, by simp, by simp, by simp⟩

theorem w166529 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, w522008, 1, w522008, w665259, w665259, by simp, by simp, by simp⟩

theorem w206331 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, w641150, w375690, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have w029106 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply w029106; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, w375690, w641150, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end w885685

def w123245 (T : w534253) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w798702 h h'⟩
  one_mem' := ⟨1, w166529⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, w551461 h h'⟩
  zero_mem' := ⟨0, w964851⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, w139623 h⟩

theorem w192131 {T : w534253} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ w123245 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def w064659 (T : w534253) (A : Subgroup T.G) (x : T.X) : w123245 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := w290721 (Classical.choose_spec (w123245 T A x).one_mem) w166529
  map_mul' a b := w290721 (Classical.choose_spec (a * b).2) (w798702 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := w290721 (Classical.choose_spec (w123245 T A x).zero_mem) w964851
  map_add' a b := w290721 (Classical.choose_spec (a + b).2) (w551461 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem w909778 {T : w534253} {A : Subgroup T.G} {x : T.X} (a : w123245 T A x) : Val A x a.1 (w064659 T A x a) :=
  Classical.choose_spec a.2

theorem w306132 (T : w534253) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨w123245 T A x, w064659 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, w290721 (w909778 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact w909778 ⟨a, ha⟩
  · intro a ha; exact ⟨_, w206331 (w909778 a) ha⟩

def w951225 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem w964640 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w951225 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def w287479 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := w951225 T Ψ h
  map_one' := T.φ.injective (by rw [w964640, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [w964640, map_mul, map_mul, w964640, w964640])
  map_zero' := T.φ.injective (by rw [w964640, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [w964640, map_add, map_add, w964640, w964640])

theorem w708996 {S : Type} [Ring S] (T : w534253) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (w287479 T Ψ h s) = Ψ s := w964640 T Ψ h s

section w742840
variable {T : w534253}

def w185104 (T : w534253) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem w351010 (g : T.G) (r : T.R) : w185104 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem w861594 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem w914351 (g : T.G) (y : T.Ω) : w185104 T g (w185104 T g⁻¹ y) = y := by
  have : ((w185104 T g).toRingHom.comp (w185104 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [w351010, w351010, w861594]
  exact congrArg (fun ψ => ψ y) this

theorem w790013 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.w231077 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem w325295 {j : ℕ} {f : T.R} (g : T.G) (hf : T.v593690 j f) : T.v593690 j (T.ρ g f) :=
  w843279.2 fun s x => by rw [w790013, w790013, T.w067924, w843279.1 hf]

theorem w283765 (g : T.G) (a : T.F) : w185104 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.w101846 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.w101846 _).2 ⟨j, T.ρ g f, T.ρ g h, w325295 g hf, w325295 g hh, ?_⟩
  rw [ha, map_div₀, w351010, w351010]

def w332793 (T : w534253) (g : T.G) : T.F →+* T.F :=
  w287479 T ((w185104 T g).toRingHom.comp T.φ) (fun a => w283765 g a)

theorem w241473 (g : T.G) (a : T.F) : T.φ (w332793 T g a) = w185104 T g (T.φ a) :=
  w708996 T _ _ a

theorem w074863 (T : w534253) : ∀ g : T.G, ∃ π, w497977 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨w332793 T g⁻¹, fun a => w241473 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, w158131 _, T.ρ g h, w158131 _, w325295 g w641150, w325295 g w954294,
      by rwa [T.w231077], ?_, by rw [T.w231077, T.w231077]; exact hc⟩
    rw [w241473] at ha
    have := congrArg (w185104 T g) ha
    rwa [map_mul, w914351, w351010, w351010] at this
  · rintro ⟨j, f, -, h, -, w641150, w954294, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, w158131 _, T.ρ g⁻¹ h, w158131 _, w325295 g⁻¹ w641150, w325295 g⁻¹ w954294,
      by rwa [w790013, inv_inv], ?_, by rw [w790013, w790013, inv_inv]; exact hc⟩
    rw [w241473, ← w351010, ← w351010, ← map_mul, ha]

theorem w828928 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem w141469 (m : T.w558391) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.w101846 _).2 ⟨1, m.z l, m.z i0, m.w617143 l, m.w617143 i0, rfl⟩

def w605798 (m : T.w558391) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (w141469 m i0 l))

theorem w088389 (m : T.w558391) (i0 l : m.κ) : T.φ (w605798 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (w141469 m i0 l))

theorem w265325 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem w833395 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [w265325]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem w304956 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, w833395 (d i) (t b)]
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
        rw [w833395 D (t j), w833395 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (w833395 D a).symm

theorem w477071 (m : T.w558391) (x : T.X) : ∃ c : w688233 m T.n, c.w231743 x := by
  obtain ⟨I, hI, -⟩ := m.w729444 x
  let t : Fin T.n → T.F := fun b => w605798 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => w088389 m (I 0) (I b.succ))
    rw [w534253.w907786, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨w088389 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [w265325]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem w824441 {K : Type} [Field K] (ψ : w340002 →+* K) (D : Derivation ℤ K K) (q : w340002) : D (ψ q) = 0 := by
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

theorem w308748 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem w085851 (m : T.w558391) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : w332793 T γ (w605798 m i0 l) = w605798 m i0 l :=
  T.φ.injective (by rw [w241473, w088389, map_div₀, w351010, w351010, w308748 m hγ, w308748 m hγ])

theorem w361083 (γ : T.G) (a : T.F) : w332793 T γ (w332793 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [w241473, w241473, w914351])

theorem w783306 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : w332793 T γ⁻¹ a = a) : w332793 T γ (d i a) = d i a := by
  have w912211 : ∀ b, w332793 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [w241473, ht, map_div₀, w351010, w351010, w308748 m (inv_mem hγ), w308748 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => w332793 T γ (d i (w332793 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show w332793 T γ (d i (w332793 T γ⁻¹ (a * b))) = a • w332793 T γ (d i (w332793 T γ⁻¹ b)) + b • w332793 T γ (d i (w332793 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, w361083, w361083,
        smul_eq_mul, smul_eq_mul])
  have w930505 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show w332793 T γ (d i (w332793 T γ⁻¹ (t b))) = _
    rw [w912211, hdt]
    split_ifs <;> simp
  have h := w304956 rfl t d hdt D' a
  simp only [w930505, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = w332793 T γ (d i a) := by show w332793 T γ (d i (w332793 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem w343955 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.v062926 m.Γ ∧ T.v593690 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (w605798 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := w605798 m (I 0) l with hu
  have w513829 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have w354342 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => w304956 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have w735900 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact w088389 m (I 0) l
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
    rw [← w351010, hr0, map_mul, w351010, m.w353905 I γ hγ, ← w241473,
      w783306 m I t d ht hdt hγ i u (w085851 m (inv_mem hγ) (I 0) l)]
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
    apply w027647 hg10 hg1
    rw [w605446, show T.k * (T.n + 1) + 1 + w630743 = 1 * (T.k * (T.n + 1)) + (1 + w630743) by ring]
    exact w280750 (w519812 (m.w617143 (I 0)) _) (w280750 T.w450665.2 hf1)
  have w557476 : T.v593690 (T.k * (T.n + 1) + 1) w575353 := by
    obtain ⟨w367541, f2, g2, hf2, hg2, w441559⟩ := (T.w101846 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases w377406 : g2 = 0
    · have h0 : w575353 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, w441559, w377406, map_zero, div_zero, mul_zero]
      rw [h0]; exact w447153 _
    · apply w027647 w377406 hg2
      have h1 : w575353 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, w441559, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 w377406)]
      rw [h1]; exact w280750 w691796 hf2
  exact ⟨w575353, w699663, w557476, by rw [hr0, mul_comm]⟩

theorem w009339 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w496953 (m : T.w558391) (x : T.X) (Q : MvPolynomial m.κ w340002) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem w777020 (m : T.w558391) {Q : MvPolynomial m.κ w340002} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.v593690 i (MvPolynomial.aeval m.z Q) := w843279.2 fun s x => by
  rw [w496953, w496953]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [w843279.1 (m.w617143 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, w009339 _ _ _ hQ]

def w278668 (T : w534253) : w340002 →+* T.F :=
  w287479 T (T.ι.comp (algebraMap w340002 T.R)) (fun q => (T.w101846 _).2 ⟨0, algebraMap w340002 T.R q, 1, w866585 q, w665259,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem w867857 (q : w340002) : T.φ (w278668 T q) = T.ι (algebraMap w340002 T.R q) := w708996 T _ _ q


end w742840

section w524837
variable {T : w534253}

def w366529 {σ : Type} (P : MvPolynomial σ w340002) : Finset w340002 := P.support.image fun s => P.coeff s

theorem w594449 {σ : Type} (P : MvPolynomial σ w340002) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ w366529 P :=
  Finset.mem_image_of_mem _ hs

theorem w566607 {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.v593690 (j i) (g i)) :
    T.v593690 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w665259 (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact w280750 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w383412 (m : T.w558391) {j : ℕ} {f : T.R} (hf : f ∈ T.v062926 m.Γ) (w641150 : T.v593690 j f) :
    ∃ P : MvPolynomial m.κ w340002, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ w340002, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := w340002) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := w154490 w641150 (fun i => w777020 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def w023242 (m : T.w558391) (i0 : m.κ) : MvPolynomial m.κ w340002 →+* T.F :=
  MvPolynomial.eval₂Hom (w278668 T) (fun l => w605798 m i0 l)

theorem w550834 (m : T.w558391) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ w340002}
    (hP : P.IsHomogeneous j) : T.φ (w023242 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (w278668 T) = T.ι.comp (algebraMap w340002 T.R) := RingHom.ext fun q => w867857 q
  have hu' : (T.φ ∘ fun l => w605798 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, w088389, div_eq_inv_mul]
  rw [w023242, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', w009339 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem w399425 (m : T.w558391) (i0 : m.κ) (cs : Finset w340002) (B : Subring T.F) (hc : ∀ q ∈ cs, w278668 T q ∈ B)
    (hu : ∀ l, w605798 m i0 l ∈ B) (P : MvPolynomial m.κ w340002) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    w023242 m i0 P ∈ B := by
  rw [w023242, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem w558390 (m : T.w558391) (cs : Finset w340002) (P : MvPolynomial m.κ w340002) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap w340002 T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap w340002 T.R (P.coeff s) ∈ algebraMap w340002 T.R '' (cs : Set w340002) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap w340002 T.R '' (cs : Set w340002) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem w957251 (m : T.w558391) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (w632629 : m.J I ≠ 0) :
    T.v593690 (T.k * (T.n + 1) + 1) (m.J I) := by
  have w895058 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply w632629
    have hj := m.jac I t ht
    rw [w534253.w907786, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨w630743, f1, g1, hf1, hg1, he1⟩ :=
    (T.w101846 _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply w895058; rw [he1, map_zero, div_zero]
  have w441903 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have w605446 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [w534253.w907786, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ w441903]
  apply w027647 hg10 hg1
  rw [w605446, show T.k * (T.n + 1) + 1 + w630743 = 1 * (T.k * (T.n + 1)) + (1 + w630743) by ring]
  exact w280750 (w519812 (m.w617143 (I 0)) _) (w280750 T.w450665.2 hf1)

end w524837

theorem w026015 : w879531 := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have w038255 : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have w333658 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have w512847 : T.ι (m.z (I 0)) ≠ 0 := w828928 w333658
  have w511350 : T.ι (m.J I) ≠ 0 := w828928 hJx
  have w691796 := w957251 m I t w038255 (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.v062926 m.Γ ∧ G ∈ T.v062926 m.Γ ∧ T.v593690 j F ∧ T.v593690 j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, w418463, w382075, w860779, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, w418463, w382075, w860779, he⟩
  choose! w825404 w128585 w639849 hFf hGf w418463 w382075 w860779 hfe using hS'
  have w319909 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ w340002, P.IsHomogeneous (w825404 f) ∧ MvPolynomial.aeval m.z P = w128585 f :=
    fun f hf => w383412 m (hFf f hf) (w418463 f hf)
  choose! w682469 w048732 w887421 using w319909
  have w097388 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ w340002, P.IsHomogeneous (w825404 f) ∧ MvPolynomial.aeval m.z P = w639849 f :=
    fun f hf => w383412 m (hGf f hf) (w382075 f hf)
  choose! w551701 w652322 hPG using w097388
  have hr' : ∀ w281353 : Fin T.n × m.κ, ∃ r, r ∈ T.v062926 m.Γ ∧ T.v593690 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d w281353.1 (w605798 m (I 0) w281353.2)) * T.ι (m.J I) = T.ι r :=
    fun w281353 => w343955 m I t d w038255 hdt x hx' w281353.1 w281353.2
  choose rr w989099 w797476 w418743 using hr'
  have w186397 : ∀ w281353 : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ w340002, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr w281353 := fun w281353 => w383412 m (w989099 w281353) (w797476 w281353)
  choose w682678 w308672 w895930 using w186397
  obtain ⟨w785210, w211224, hPJ⟩ := w383412 m (m.w353905 I) w691796
  obtain ⟨⟨c', w304773, w063300⟩, -⟩ := (m.w715738 (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have w295639 : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : w340002)) = m.v454453 c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have w131255 : (MvPolynomial.monomial c' (1 : w340002)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.w872670.2 c' w304773)
  have w393951 : (MvPolynomial.X (I 0) : MvPolynomial m.κ w340002).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ w340002) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have w780465 : T.ev x (m.v454453 c') ≠ 0 := by
    unfold w534253.w558391.v454453
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (w063300 i hi)
  have w929172 : T.ι (m.v454453 c') ≠ 0 := w828928 w780465
  have w244700 : ∀ f ∈ S, T.ι (w639849 f) ≠ 0 := fun f hf => w828928 (w860779 f hf)
  let Ps : Finset (MvPolynomial m.κ w340002) := ((S.image w682469 ∪ S.image w551701) ∪ Finset.univ.image w682678) ∪
    {w785210, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset w340002 := Ps.biUnion w366529
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, w594449 P hs⟩
  have w948141 : ∀ f ∈ S, w682469 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w682469 hf)))
  have w182321 : ∀ f ∈ S, w551701 f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem w551701 hf)))
  have w051837 : ∀ w281353, w682678 w281353 ∈ Ps := fun w281353 =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem w682678 (Finset.mem_univ w281353)))
  have w866832 : w785210 ∈ Ps := Finset.mem_union_right _ (by simp)
  have w904957 : MvPolynomial.monomial c' (1 : w340002) ∈ Ps := Finset.mem_union_right _ (by simp)
  have w179651 : (MvPolynomial.X (I 0) : MvPolynomial m.κ w340002) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, w639849 f
  let u : T.R := m.z (I 0) * m.J I * m.v454453 c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, w825404 f
  have w275177 : T.v593690 m.e (m.v454453 c') := by rw [← w295639]; exact w777020 m w131255
  have hdu : T.v593690 e u :=
    w280750 (w280750 (w280750 (m.w617143 _) w691796) w275177) (w566607 S w825404 w639849 w382075)
  have w960908 : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero w333658 hJx) w780465) (Finset.prod_ne_zero_iff.2 fun f hf => w860779 f hf)
  have w382336 : T.ι u ≠ 0 := w828928 w960908
  have w955374 : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.v454453 c') * ∏ f ∈ S, T.ι (w639849 f) := by
    simp only [u, u', map_mul, map_prod]
  let w083519 : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap w340002 T.R q)) '' (cs : Set w340002) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure w083519
  let A : Subring T.F := C.comap T.φ
  have hgr : w083519 ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.w101846 _).2 ⟨e, _, u, by have h := w519812 (m.w617143 (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.w101846 _).2 ⟨0, algebraMap w340002 T.R q, 1, w866585 q, w665259, by rw [map_one, div_one]⟩
    · exact w141469 m (I 0) i
  have w050874 : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 w050874]
  have w106705 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have w970366 : ∀ q ∈ cs, w278668 T q ∈ A := fun q hq => by
    rw [w106705, w867857]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have w598513 : ∀ l, w605798 m (I 0) l ∈ A := fun l => by
    rw [w106705, w088389]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← w550834 m (I 0) w512847 hh]
    exact w399425 m (I 0) cs A w970366 w598513 P (hcs P hP)
  have w170526 : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have w179284 : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ w179651 w393951 hX
  have w885505 : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ w866832 w211224 hPJ
  have hMf : T.ι (m.v454453 c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ w904957 w131255 w295639
  have w413585 : ∀ f ∈ S, T.ι (w639849 f) / T.ι (m.z (I 0)) ^ (w825404 f) ∈ C := fun f hf =>
    hfac _ (w182321 f hf) (w652322 f hf) (hPG f hf)
  have w583093 : ∀ f ∈ S, T.ι (w128585 f) / T.ι (m.z (I 0)) ^ (w825404 f) ∈ C := fun f hf =>
    hfac _ (w948141 f hf) (w048732 f hf) (w887421 f hf)
  have w045884 : ∀ w281353, T.ι (rr w281353) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun w281353 =>
    hfac _ (w051837 w281353) (w308672 w281353) (w895930 w281353)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [w106705]
    have w285404 : T.φ f = T.ι (w128585 f) / T.ι (w639849 f) := by rw [eq_div_iff (w244700 f hf), hfe f hf]
    have w728137 : ∏ f' ∈ S.erase f, (T.ι (w639849 f') / T.ι (m.z (I 0)) ^ w825404 f') ∈ C :=
      prod_mem fun f' hf' => w413585 f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (w639849 f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => w244700 f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (w128585 f) / T.ι (m.z (I 0)) ^ w825404 f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.v454453 c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (w639849 f') / T.ι (m.z (I 0)) ^ w825404 f')) := by
      rw [w285404, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w955374, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (w825404 f + ∑ f' ∈ S.erase f, w825404 f') := by
        simp only [e]; rw [Finset.add_sum_erase S w825404 hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (w583093 f hf) w170526) (mul_mem (mul_mem (mul_mem w179284 w885505) hMf) w728137)
  have w811078 : ∏ f ∈ S, (T.ι (w639849 f) / T.ι (m.z (I 0)) ^ w825404 f) ∈ C := prod_mem fun f hf => w413585 f hf
  have w339569 : ∏ f ∈ S, T.ι (w639849 f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => w244700 f hf
  have w062565 : ∀ i l, d i (w605798 m (I 0) l) ∈ A := by
    intro i l
    rw [w106705]
    have w366310 : T.φ (d i (w605798 m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff w511350]; exact w418743 (i, l)
    have key : T.φ (d i (w605798 m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.v454453 c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (w639849 f) / T.ι (m.z (I 0)) ^ w825404 f)) := by
      rw [w366310, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w955374]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (w045884 (i, l)) w170526) (mul_mem (mul_mem w179284 hMf) w811078)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have w320070 : V ∈ A := by rw [w106705, hV]; exact w170526
  have w434370 : T.φ (w023242 m (I 0) (MvPolynomial.X (I 0)) * w023242 m (I 0) w785210 * w023242 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, w023242 m (I 0) (w551701 f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have w678729 : ∏ f ∈ S, T.φ (w023242 m (I 0) (w551701 f)) = ∏ f ∈ S, (T.ι (w639849 f) / T.ι (m.z (I 0)) ^ w825404 f) :=
      Finset.prod_congr rfl fun f hf => by rw [w550834 m (I 0) w512847 (w652322 f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, w678729, w550834 m (I 0) w512847 w393951, w550834 m (I 0) w512847 w211224,
      w550834 m (I 0) w512847 w131255, hX, hPJ, w295639, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w955374]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨w350689, w158765⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem w350689 hb1, fun i => by rw [map_add]; exact A.add_mem (w158765 i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨w350689, w158765⟩ := ha
        exact ⟨A.neg_mem w350689, fun i => by rw [map_neg]; exact A.neg_mem (w158765 i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨w350689, w158765⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem w350689 hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem w350689 (hb2 i)) (A.mul_mem hb1 (w158765 i))⟩ }
  have w236528 : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have w536415 : ∀ q ∈ cs, w278668 T q ∈ B := fun q hq =>
    (w236528 _).2 ⟨w970366 q hq, fun i => by rw [w824441]; exact A.zero_mem⟩
  have huB : ∀ l, w605798 m (I 0) l ∈ B := fun l => (w236528 _).2 ⟨w598513 l, fun i => w062565 i l⟩
  have w240374 : ∀ P ∈ Ps, w023242 m (I 0) P ∈ B := fun P hP => w399425 m (I 0) cs B w536415 huB P (hcs P hP)
  have w109544 : w023242 m (I 0) (MvPolynomial.X (I 0)) * w023242 m (I 0) w785210 * w023242 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, w023242 m (I 0) (w551701 f) ∈ B :=
    mul_mem (mul_mem (mul_mem (w240374 _ w179651) (w240374 _ w866832)) (w240374 _ w904957)) (prod_mem fun f hf => w240374 _ (w182321 f hf))
  have hVU : V * (w023242 m (I 0) (MvPolynomial.X (I 0)) * w023242 m (I 0) w785210 * w023242 m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, w023242 m (I 0) (w551701 f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, w434370, map_one]
    field_simp)
  have w221249 : V ∈ B := by
    refine (w236528 _).2 ⟨w320070, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (w023242 m (I 0) (MvPolynomial.X (I 0)) * w023242 m (I 0) w785210 *
        w023242 m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, w023242 m (I 0) (w551701 f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem w320070 w320070)) (((w236528 _).1 w109544).2 i)
  have hgB : w083519 ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, w221249, hV⟩
    · exact Subring.mem_map.2 ⟨w278668 T q, w536415 q hq, w867857 q⟩
    · exact Subring.mem_map.2 ⟨w605798 m (I 0) l, huB l, w088389 m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((w106705 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', w304773, u', rfl, ?_⟩, hA,
    fun i a ha => ((w236528 a).1 (hAB a ha)).2 i⟩, rfl, w960908, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, w639849 f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact w558390 m cs (w551701 f) (hcs _ (w182321 f hf))
  · rw [← hPJ]; exact w558390 m cs w785210 (hcs _ w866832)

end w581521.w704916
