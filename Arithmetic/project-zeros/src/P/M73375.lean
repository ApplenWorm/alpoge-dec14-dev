module
public import P.M06988
public import P.M82878
public import P.M98200
import P.M67785
import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
namespace w524132
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem w668909 {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (w254762 : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) w254762 (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem w501820 (sc : w816080) : 1 ≤ sc.T := by linarith [sc.w487912]

theorem w318352 (sc : w816080) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (w501820 sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem w447122 (hT : w648824.w841544 sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine w668909 (N := 200) (by norm_num) (by norm_num) (w501820 sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def w387122 (sc : w816080) (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : w816080 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (w501820 sc) (by norm_num))
  w487912 := w447122 hT
  w935568 := (w318352 sc).trans (sc.w935568.trans (le_self_pow₀ (by linarith [sc.w487912, sc.w935568]) (by norm_num)))
  w126749 := sc.w126749
  w174030 := sc.w174030.trans (one_div_le_one_div_of_le (by linarith [w447122 hT]) (w318352 sc))
  w282656 := sc.w282656
  w840497 := sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le (by linarith [sc.w487912]))
    (div_le_div_of_nonneg_left sc.w126749.le (by linarith [w447122 hT]) (w318352 sc)) 4)
  w659948 := hΛ

theorem w284835 {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have w404670 : 0 ≤ sc.T := by linarith [sc.w487912]
  have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have w417284 : 1 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg w736210 _) (pow_nonneg w404670 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670 sc.w935568 ce) (pow_nonneg w736210 _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ w417284 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem w116127 (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (w981415 : sc.n * Real.log sc.Y ≤ Z) : w648824.w841544 (w387122 sc hT hΛ) := by
  have w857782 := w501820 sc
  have w404670 : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := w668909 (N := 200) (by norm_num) (by positivity) w857782
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul w404670]
    exact w981415.trans (w668909 (N := 1000000) (by norm_num) (by linarith) w857782 hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul w404670]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))

theorem w048516 (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (w387122 sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.w487912])]
  exact hx.trans (w668909 (N := 1000000) (by norm_num) w512847 (w501820 sc) hZT (by norm_num))

theorem w375172 (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (w387122 sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.w487912])]
  convert ho using 2
  norm_num

theorem w937343 (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    w648824.v670591 (w387122 sc hT hΛ) 1 ≤ w648824.v670591 sc 6 := by
  unfold w648824.v670591
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.w487912])]
  exact Real.rpow_le_rpow_of_exponent_le (w501820 sc) (by norm_num)

theorem w360009 (hT : w648824.w841544 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (w387122 sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.w487912, sc.w935568]) (by norm_num)

theorem w922299 (hT : w648824.w841544 sc) (w646187 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((w387122 sc hT w646187).G * (w387122 sc hT w646187).T) ^ 280 ≤ (w387122 sc hT w646187).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have w417284 : 1 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg w736210 _) (Real.rpow_nonneg (by linarith [sc.w487912]) _))
          (mul_le_mul_of_nonneg_left ((w318352 sc).trans sc.w935568) (pow_nonneg w736210 _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ w417284 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem v105279 (hT : w648824.w841544 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (w981415 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ) (w617200 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le w961946 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (w448493 : v477383.v542217 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : v477383.v542217 y (sc.G ^ 5) (sc.G ^ 31) o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (2 * ε + w648824.v670591 sc 6) fun P => w838105 (δ + 4 * ε + 4 * o + w648824.v670591 sc 6) (w558227 P) (yp P) := by
  have w646187 := w284835 he hΛ
  have w019127 : 0 ≤ Z := by linarith
  have w032394 := w937343 hT w646187
  have hD := w877657 (sc := w387122 sc hT w646187) (w116127 hT w646187 w512847 hZT w981415) hτ w925897
    (w048516 hT w646187 w019127 hZT w617200) hq (fun α => w048516 hT w646187 w019127 hZT (hlq α)) hQ
    (fun α => w048516 hT w646187 w019127 hZT (w497336 α)) hle (w375172 hT w646187 ho)
    (v477383.w975957 w448493 (w360009 hT w646187) le_rfl le_rfl)
    (v477383.w975957 hyR (w360009 hT w646187) le_rfl le_rfl) w813229 w716559 hξ hy
  refine v052466.w953472.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem w766404 (hT : w648824.w841544 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (w981415 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ) (w617200 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le w961946 ξ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (w448493 : v477383.v542217 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : v477383.v542217 y (sc.G ^ 5) (sc.G ^ 31) o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (2 * ε + w648824.v670591 sc 6) fun P => w838105 (δ + 4 * ε + 4 * o + w648824.v670591 sc 6) (w558227 P)
      (fun E => w381257 Finset.univ (fun α => θ • w851296 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have w646187 := w284835 he hΛ
  have w019127 : 0 ≤ Z := by linarith
  have w032394 := w937343 hT w646187
  have hD := w894164 (sc := w387122 sc hT w646187) (w116127 hT w646187 w512847 hZT w981415) hτ w925897
    (w048516 hT w646187 w019127 hZT w617200) hq (fun α => w048516 hT w646187 w019127 hZT (hlq α)) hQ
    (fun α => w048516 hT w646187 w019127 hZT (w497336 α)) θ (w048516 hT w646187 w019127 hZT hθ) hle (w375172 hT w646187 ho)
    (v477383.w975957 w448493 (w360009 hT w646187) le_rfl le_rfl)
    (v477383.w975957 hyR (w360009 hT w646187) le_rfl le_rfl) w813229 w716559 hξ hy
  refine v052466.w953472.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : w648824.w841544 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (w981415 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ) (w617200 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (w448493 : v477383.v542217 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : v477383.v542217 y (sc.G ^ 5) (sc.G ^ 31) o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε)
    (hD : sc.ω.w953472 (1 / 4) fun P => w838105 δ (w558227 P) (yp P)) :
    Le w961946 ξ y (δ + 4 * ε + 4 * o + w648824.v670591 sc 6) := by
  have w646187 := w284835 he hΛ
  have w019127 : 0 ≤ Z := by linarith
  have w032394 := w937343 hT w646187
  have hU := w087791 (sc := w387122 sc hT w646187) (w116127 hT w646187 w512847 hZT w981415) hτ w925897
    (w048516 hT w646187 w019127 hZT w617200) hq (fun α => w048516 hT w646187 w019127 hZT (hlq α)) hQ
    (fun α => w048516 hT w646187 w019127 hZT (w497336 α)) hε (w375172 hT w646187 ho)
    (v477383.w975957 w448493 (w360009 hT w646187) le_rfl le_rfl)
    (v477383.w975957 hyR (w360009 hT w646187) le_rfl le_rfl) w813229 w716559 hξ hy hD
  exact v477383.w879698 hU (by linarith)

theorem w015536 (hT : w648824.w841544 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (w512847 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (w981415 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ) (w617200 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : w889322 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : v477383.v542217 y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (w716559 : ∀ P, Eqv (yp P))
    (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (ε + w648824.v670591 sc 6) fun P =>
      ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E → w225675 (w962033 (yp P E)) ≤ ε + 4 * o + w648824.v670591 sc 6 := by
  have w646187 := w284835 he hΛ
  have w019127 : 0 ≤ Z := by linarith
  have w032394 := w937343 hT w646187
  have hN := w439101 (sc := w387122 sc hT w646187) (w116127 hT w646187 w512847 hZT w981415)
    (w922299 hT w646187 hΛ) hτ w925897
    (w048516 hT w646187 w019127 hZT w617200) hq (fun α => w048516 hT w646187 w019127 hZT (hlq α)) (w375172 hT w646187 ho)
    (v477383.w975957 hyR (w360009 hT w646187) le_rfl le_rfl) w716559 hy
  refine v052466.w953472.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end w524132
end w920300.v359527
