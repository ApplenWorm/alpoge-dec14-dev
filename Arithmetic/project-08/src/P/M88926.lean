module

public import P.M75310

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w721881

open Polynomial w621536 w526214 w954733 w584400 w125863

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P) (p : 𝓑.v185394 ⊕ ι)

abbrev w640733 : Subalgebra P.L Y.E := w461946 Y (w842437 Y p) (w105492 Y p).isPrime

theorem w171237 {s : w708171 Y} (hs : s ∉ w842437 Y p) :
    PowerSeries.constantCoeff (v393700 Y p s) ≠ 0 := by
  rw [w940111]
  exact fun h => hs ((w392165 Y).2 h)

def v198511 (f : w640733 Y p) : w708171 Y := Classical.choose f.2

theorem w768691 (f : w640733 Y p) : v198511 Y p f ∉ w842437 Y p := (Classical.choose_spec f.2).1

theorem w666209 (f : w640733 Y p) : (v198511 Y p f : Y.E) * f ∈ w708171 Y := (Classical.choose_spec f.2).2

def w930249 (f : w640733 Y p) : PowerSeries P.L :=
  v393700 Y p ⟨_, w666209 Y p f⟩ * (v393700 Y p (v198511 Y p f))⁻¹

theorem w258829 (f : w640733 Y p) {s : w708171 Y}
    (w827350 : (s : Y.E) * f ∈ w708171 Y) : w930249 Y p f * v393700 Y p s = v393700 Y p ⟨_, w827350⟩ := by
  set d := v198511 Y p f
  have hd := w171237 Y p (w768691 Y p f)
  have e : (⟨_, w666209 Y p f⟩ : w708171 Y) * s = ⟨_, w827350⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (v393700 Y p) e
  rw [map_mul, map_mul] at e'
  calc w930249 Y p f * v393700 Y p s
      = v393700 Y p ⟨_, w666209 Y p f⟩ * v393700 Y p s * (v393700 Y p d)⁻¹ := by rw [w930249]; ring
    _ = v393700 Y p ⟨_, w827350⟩ * (v393700 Y p d * (v393700 Y p d)⁻¹) := by rw [e']; ring
    _ = v393700 Y p ⟨_, w827350⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem w596265 (f : w640733 Y p) {s : w708171 Y} (hs : s ∉ w842437 Y p)
    (w827350 : (s : Y.E) * f ∈ w708171 Y) (z : PowerSeries P.L) (hz : z * v393700 Y p s = v393700 Y p ⟨_, w827350⟩) :
    w930249 Y p f = z := by
  have hs' := w171237 Y p hs
  calc w930249 Y p f = w930249 Y p f * v393700 Y p s * (v393700 Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [w258829 Y p f w827350, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem v593663 : (1 : w708171 Y) ∉ w842437 Y p := by
  rw [w392165, map_one]; exact one_ne_zero

theorem w376214 (c : P.L) : w930249 Y p (algebraMap P.L (w640733 Y p) c) = algebraMap P.L _ c := by
  have w827350 : ((1 : w708171 Y) : Y.E) * (algebraMap P.L (w640733 Y p) c : Y.E) ∈ w708171 Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (w708171 Y).algebraMap_mem c
  refine w596265 Y p _ (v593663 Y p) w827350 _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (v393700 Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : w708171 Y) : Y.E) * ((algebraMap P.L (w640733 Y p) c : w640733 Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem w227843 (f g : w640733 Y p) : v198511 Y p f * v198511 Y p g ∉ w842437 Y p :=
  (w105492 Y p).isPrime.mul_notMem (w768691 Y p f) (w768691 Y p g)

def w724253 : w640733 Y p →ₐ[P.L] PowerSeries P.L where
  toFun := w930249 Y p
  map_one' := by simpa using w376214 Y p 1
  map_mul' f g := by
    have hm : ((v198511 Y p f * v198511 Y p g : w708171 Y) : Y.E) * ((f * g : w640733 Y p) : Y.E) =
        ((v198511 Y p f : Y.E) * f) * ((v198511 Y p g : Y.E) * g) := by push_cast; ring
    refine w596265 Y p (f * g) (w227843 Y p f g) (hm ▸ mul_mem (w666209 Y p f)
      (w666209 Y p g)) _ ?_
    rw [map_mul, show w930249 Y p f * w930249 Y p g * (v393700 Y p (v198511 Y p f) * v393700 Y p (v198511 Y p g)) =
      (w930249 Y p f * v393700 Y p (v198511 Y p f)) * (w930249 Y p g * v393700 Y p (v198511 Y p g)) by ring,
      w258829 Y p f (w666209 Y p f),
      w258829 Y p g (w666209 Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using w376214 Y p 0
  map_add' f g := by
    have hm : ((v198511 Y p f * v198511 Y p g : w708171 Y) : Y.E) * ((f + g : w640733 Y p) : Y.E) =
        (v198511 Y p g : Y.E) * ((v198511 Y p f : Y.E) * f) + (v198511 Y p f : Y.E) * ((v198511 Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (v198511 Y p g : Y.E) * ((v198511 Y p f : Y.E) * f) + (v198511 Y p f : Y.E) * ((v198511 Y p g : Y.E) * g)
        ∈ w708171 Y :=
      add_mem (mul_mem (v198511 Y p g).2 (w666209 Y p f)) (mul_mem (v198511 Y p f).2 (w666209 Y p g))
    refine w596265 Y p (f + g) (w227843 Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show w930249 Y p f * (v393700 Y p (v198511 Y p f) * v393700 Y p (v198511 Y p g)) =
      (w930249 Y p f * v393700 Y p (v198511 Y p f)) * v393700 Y p (v198511 Y p g) by ring,
      show w930249 Y p g * (v393700 Y p (v198511 Y p f) * v393700 Y p (v198511 Y p g)) =
      (w930249 Y p g * v393700 Y p (v198511 Y p g)) * v393700 Y p (v198511 Y p f) by ring,
      w258829 Y p f (w666209 Y p f),
      w258829 Y p g (w666209 Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := w376214 Y p c

theorem w290198 {f : Y.E} (hf : f ∈ w708171 Y) :
    w930249 Y p ⟨f, w784135 Y _ hf⟩ = v393700 Y p ⟨f, hf⟩ := by
  have w827350 : ((1 : w708171 Y) : Y.E) * f ∈ w708171 Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine w596265 Y p _ (v593663 Y p) w827350 _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : w708171 Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem w903648 : w930249 Y p ⟨_, w784135 Y _ (w486123 Y p)⟩ = PowerSeries.X := by
  rw [w290198 Y p (w486123 Y p)]
  have e : (⟨Y.v901826 p, w486123 Y p⟩ : w708171 Y) = ⟨_, w713358 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (w615306 Y p)
  rw [e, w526214.v393700, w873779, w295682.w176339 𝓑.D (P.x p) 𝓑.w308399]
  simp

theorem w952562 (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (w930249 Y p ⟨_, w784135 Y _ (w168279 Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [w290198 Y p (w168279 Y l), w526214.v393700, w160215, w295682.w501719, w295682.w697251]

theorem w740036 : (⟨_, w476055 Y p⟩ : w708171 Y) ∉ w842437 Y p := by
  rw [w392165, w763839]; exact one_ne_zero

theorem w833986 (f : w640733 Y p) (h : PowerSeries.constantCoeff (w930249 Y p f) = 0) :
    (f : Y.E) / Y.v901826 p ∈ w640733 Y p := by
  have hn : v080867 Y p ⟨_, w666209 Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (w258829 Y p f (w666209 Y p f))
    rw [map_mul, h, zero_mul, w940111] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := w372176 Y p ⟨_, w666209 Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have w494006 : (v198511 Y p f : Y.E) * f * w310061 Y p = Y.v901826 p * c := hce
  have hs : v198511 Y p f * ⟨w310061 Y p, w476055 Y p⟩ ∉ w842437 Y p :=
    (w105492 Y p).isPrime.mul_notMem (w768691 Y p f) (w740036 Y p)
  have hm : (v198511 Y p f : Y.E) * w310061 Y p * (f / Y.v901826 p) ∈ w708171 Y := by
    rw [show (v198511 Y p f : Y.E) * w310061 Y p * (f / Y.v901826 p) =
      (v198511 Y p f : Y.E) * f * w310061 Y p / Y.v901826 p by ring, w494006, mul_div_cancel_left₀ _ (w211839 Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem w043407 : Y.kernel p - (Y.v901826 p)⁻¹ ∈ w640733 Y p := by
  obtain ⟨c, hc, hce⟩ := w372176 Y p ⟨_, w476055 Y p⟩
  rw [w763839, map_one, one_mul] at hce
  refine ⟨⟨_, w476055 Y p⟩, w740036 Y p, ?_⟩
  change w310061 Y p * (Y.kernel p - (Y.v901826 p)⁻¹) ∈ w708171 Y
  rw [w937771, show w310061 Y p * (w310061 Y p / Y.v901826 p - (Y.v901826 p)⁻¹) =
    (w310061 Y p * w310061 Y p - w310061 Y p) / Y.v901826 p by ring, hce, mul_div_cancel_left₀ _ (w211839 Y p)]
  exact hc

theorem w862131 {𝔪 : Ideal (w708171 Y)} (w944744 : 𝔪.IsMaximal) (w713276 : 𝔪 ≠ w842437 Y p) :
    Y.kernel p ∈ w461946 Y 𝔪 w944744.isPrime := by
  obtain ⟨b, hb, w367314⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    w713276 ((w105492 Y p).eq_of_le w944744.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := w372176 Y p b
  rw [(w392165 Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, w367314, ?_⟩
  rw [w937771, mul_div_assoc', hce, mul_div_cancel_left₀ _ (w211839 Y p)]
  exact hc

theorem w338011 {p' : 𝓑.v185394 ⊕ ι} (h : p ≠ p') : (Y.v901826 p')⁻¹ ∈ w640733 Y p := by
  refine ⟨⟨_, w486123 Y p'⟩, ?_, ?_⟩
  · rw [w392165, w680007]
    exact sub_ne_zero.2 (w061478 h)
  · change Y.v901826 p' * (Y.v901826 p')⁻¹ ∈ w708171 Y
    rw [mul_inv_cancel₀ (w211839 Y p')]
    exact one_mem _

theorem w764490 {f : Y.E} (hf : f ∈ w708171 Y) : f ∈ w640733 Y p :=
  w784135 Y _ hf

def w683356 : w262670 Y where
  Λ := Option {𝔪 : Ideal (w708171 Y) // 𝔪.IsMaximal}
  O v := v.elim (w260266 Y) fun 𝔪 => w461946 Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨w842437 Y p, w105492 Y p⟩, fun p q h =>
    w651849 Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  w658998 _ := Option.some_ne_none _
  const f hf := by
    have hB := w883771 Y fun 𝔪 w944744 => hf (some ⟨𝔪, w944744⟩)
    exact w077087 Y 0 hB (by simpa using hf none)
  w050415 j v f hf := by
    cases v with
    | none => exact w444662 Y j hf
    | some 𝔪 => exact w505615 Y j 𝔪.2.isPrime hf
  w621610 p v w573381 hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact w862131 Y p 𝔪.2 fun h => w573381 (by congr 1; exact Subtype.ext h)
  w912437 p := w043407 Y p
  w602747 r := w136152 Y r
  inf_split r h hh hsum :=
    w077087 Y r (w883771 Y fun 𝔪 w944744 => hh (some ⟨𝔪, w944744⟩) (Option.some_ne_none _)) hsum
  w488423 p := w724253 Y p
  w405222 p := w211839 Y p
  w486123 p := w764490 Y p (w486123 Y p)
  inv_mem _ _ h := w338011 Y _ h
  w566108 p l := w764490 Y p (w168279 Y l)
  w090390 p := w903648 Y p
  w804205 p l n := w952562 Y p l n
  div_mem p f hf := w833986 Y p f hf

end w721881

theorem w664098 : w721881 := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨w721881.w683356 Y⟩

end w387988.w897473
