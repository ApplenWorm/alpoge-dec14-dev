module

public import P.M48366
public import P.M08298
public import P.M13521
public import P.M59365
public import P.M93615
public import P.M27565
public import P.M89852
public import P.M37316
public import P.M47971
public import P.M90428

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080}

theorem w798091 (n m : ℕ) [NeZero n] [NeZero m] :
    v527728 fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem w590899 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : w889322 w Γ) (y : w889322 w Δ)
    {V : w131897 → Γ × Δ} (hV : w369767 V) :
    v036057 w.A.tow058570 θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : w131897 → Γ := fun o => (V o).1
  set X : w131897 → Δ := fun o => (V o).2
  have h : w369767 (v908891 A X) := hV
  obtain ⟨hA, hX, hi⟩ := w250976.1 h
  have w080042 : ∀ (ξ₁ : w889322 w Γ) (y₁ p₁ : w889322 w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (w408906 (W := w.A.tow058570) hi (w518011 (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have w773159 : ∀ (ξ₁ ξ₂ : w889322 w Γ) (y₁ y₂ : w889322 w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).v463997 = 0 := by rw [w560912.w115079, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((w986775 (W := w.A.tow058570) hi (w518011 (ξ₁.mean A hA)) (w518011 (ξ₂.mean A hA))
      (w518011 hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := w725601 θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (w889322.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : w131897 → Γ'), (v665726 : w889322 w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 X ⊞₂ y.Y X ⊞₂ θ • w851296 w.A.tow058570 A =
      (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ (θ • w851296 w.A.tow058570 X ⊞₂ y.Y X) := by
    have a1 := w080042 ξ (w889322.w780036 θ) y
    have a2 := w773159 ξ (w889322.w780036 θ) (add (w889322.w780036 θ) y) v665726
    simp only [hz, w903466.w360789] at a2
    change ξ.Y A ⊞₂ (θ • w851296 w.A.tow058570 X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ (θ • w851296 w.A.tow058570 X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • w851296 w.A.tow058570 X ⊞₂ y.Y X)) ⊞₂ θ • w851296 w.A.tow058570 A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ θ • w851296 w.A.tow058570 X =
      (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ (θ • w851296 w.A.tow058570 X ⊞₂ y.Y X) := by
    have w747348 := w773159 ξ (w889322.w780036 θ) y v665726
    simp only [hz, w903466.w360789] at w747348
    change (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • w851296 w.A.tow058570 A at w747348
    have w583709 := w080042 (add ξ (w889322.w780036 θ)) y (w889322.w780036 θ)
    change (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ (y.Y X ⊞₂ θ • w851296 w.A.tow058570 X) =
      ((ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 A) ⊞₂ y.Y X) ⊞₂ θ • w851296 w.A.tow058570 X at w583709
    rw [← w747348, ← w583709, w903466.w661912 (y.Y X)]
  change v036057 w.A.tow058570 θ (ξ.Y A ⊞₂ θ • w851296 w.A.tow058570 X ⊞₂ y.Y X ⊞₂ θ • w851296 w.A.tow058570 A) = _
  rw [e1, ← e2]
  exact hs

theorem w779608 (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * v670591 sc 2 + √(sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 +
      4 * v670591 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2) + 4 * v670591 sc 2 ^ 2) ≤
      v670591 sc 3 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have e2 : v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold v670591; norm_num
  have w694113 : v670591 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold v670591; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := v670591 sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have w532320 : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have w342177 : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le, ← Real.rpow_add w404670]
    norm_num
  have w714305 : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [w342177]
    nlinarith
  have w660186 : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have w432456 : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact w660186
  have w911673 : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h3 : 6 * r ≤ v670591 sc 3 := by
    have : v670591 sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [w694113, hr, ← Real.rpow_add w404670]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ v670591 sc 3 := h3

theorem w875487 {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (w663229 : θ ≤ 1) (hT : w841544 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (w173335 : w.w514595 sc Q a) (w473444 : w.w514595 sc Q (fun m μ => min (a m μ) θ)) (w254456 : w.w514595 sc Q (fun m μ => a m μ - θ))
    (w808425 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • a)) (w067905 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (w788417 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (w662194 : w.w514595 sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : w551197 w sc q a} {w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)}
    {w791017 : w551197 w sc q' (fun m μ => a m μ - θ)} {w595952 : w551197 w sc q (fun m μ => a m μ - θ)}
    {w704485 : w551197 w sc q ((1 / 2 : ℝ≥0) • a)} {w262807 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {w772550 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : w464626 ζ) (w124710 : w464626 w872185) (w446229 : w464626 w791017) (w681382 : w464626 w595952) (w400598 : w464626 w704485) (w765011 : w464626 w262807)
    (w809160 : w464626 w772550) {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 θ (v036057 w.A.tow058570 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • w851296 w.A.tow058570 X' ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X') ⊞₂
        θ • w851296 w.A.tow058570 Z))
      (w872185.Y Z ⊞₂ w791017.Y X') ≤ v670591 sc 3 := by
  have hm := w798091 q q'
  let y₀ : w889322 w (ZMod q × ZMod q') :=
    w062687 θ Prod.snd (v663963 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.tow889322)
  let y₁ : w889322 w (ZMod q × ZMod q') :=
    w062687 θ Prod.snd (v663963 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm w872185.tow889322)
  let y₂ : w889322 w (ZMod q × ZMod q') :=
    v663963 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm w595952.tow889322
  let w206125 : w889322 w (ZMod q × ZMod q') := w062687 θ Prod.snd (v663963 Prod.fst w668252 w872185.tow889322)
  let y₂' : w889322 w (ZMod q × ZMod q') := v663963 Prod.snd w650351 w791017.tow889322
  have hA : w623087 y₀ (add y₁ y₂) (2 * v670591 sc 2) := fun V hV =>
    w523470.w030784 hT hQ w869645 hq w173335 w473444 w254456 w808425 w067905 w788417 hζ w124710 w681382 w400598 w765011 w809160
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : w623087 (v815277 1 Prod.fst Prod.snd y₁) w206125 (v670591 sc 2) := fun V hV =>
    w523470.w135448 w663229 hT hQ w869645 hq w473444 hQ₂ w435889 w662194 w124710 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : w623087 (v815277 1 Prod.fst Prod.snd y₂) y₂' (v670591 sc 2) := fun V hV =>
    w523470.w235176 hT hQ w869645 hq w254456 w681382 w446229 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have w404670 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ v670591 sc 2 := Real.rpow_nonneg w404670 _
  have w532320 : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg w404670 _
  set E : ℝ := 2 * v670591 sc 2 + √(sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 +
      4 * v670591 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2) + 4 * v670591 sc 2 ^ 2) with hE
  have hC : w623087 (v815277 2 Prod.fst Prod.snd y₀) (add w206125 y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (w206125.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 :=
      w523470.w334466 hθ w663229 hT hQ w869645 hq w173335 w473444 w254456 w808425 hQ₂ w435889 w662194 w124710 w681382 w446229 w400598
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := w348364.w993161 hε (mul_nonneg w532320 hε) h₁ h₂ hV hd
    have hdl : dist (w206125.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      w523470.w525761 w663229 hT hQ w869645 hq w473444 w254456 w124710 w446229 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have w871354 : dist (w206125.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := w623087.v815277 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((v815277 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add w206125 y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * v670591 sc 2 +
          4 * v670591 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * v670591 sc 2) + 4 * v670591 sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((v815277 2 Prod.fst Prod.snd y₀).Y V) ((add w206125 y₂').Y V)
        ≤ dist ((v815277 2 Prod.fst Prod.snd y₀).Y V) ((v815277 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((v815277 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add w206125 y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := w623087.w145985 θ (w623087.w062687 θ Prod.fst hC) (fun o => (Z o, X' o)) w437781
  have key : dist (v036057 w.A.tow058570 θ (v036057 w.A.tow058570 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • w851296 w.A.tow058570 X' ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X') ⊞₂
        θ • w851296 w.A.tow058570 Z))
      ((w145985 θ (w062687 θ Prod.fst (add w206125 y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (w145985 θ (w062687 θ Prod.fst (add w206125 y₂'))).Y (fun o => (Z o, X' o)) = w872185.Y Z ⊞₂ w791017.Y X' :=
    w590899 θ w872185.tow889322 w791017.tow889322 w437781
  rw [hreg] at key
  exact key.trans (w779608 hT.1)

end w920300.w450190
