module

public import P.M18644
public import P.M23717
public import P.M05742
public import P.M10922
public import P.M50049
public import P.M12837
public import P.M12300

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w026712
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def w360472 (U : Set ℝ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → v617641) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then w497057 S n (v993865 r n (w868153 U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem w696892 (γ : ℝ → ℝ≥0) : w518834 p (v993865 r n γ) := by
  intro i j μ _
  simp only [v993865, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem w211614 (γ : ℝ → ℝ≥0) : w518834 p (w978905 r n γ) := by
  intro _ j μ _
  simp [w978905]

omit [Fact p.Prime] [W.IsDense] in
private theorem w204498 (γ : ℝ → ℝ≥0) : w768741 p (w978905 r n γ) := by
  intro _ j μ _
  simp [w978905]

private theorem w879104 {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (k : ℕ) : w883580.w849085 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem w100935 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) :
    w192414 n (v993865 r n (w868153 U)) := fun _ =>
  w879104 (w883580.Cone.w307353.w383446 hW hUo.measurableSet hUI le_rfl) _

private theorem w595918 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) :
    w192414 n (w978905 r n (w868153 U)) := fun _ =>
  w879104 (w883580.Cone.w307353.w383446 hW hUo.measurableSet hUI le_rfl) _

private theorem w008840 (γ : ℝ → ℝ≥0) : v993865 r n γ + v993865 r n γ ∘ Fin.rev = w978905 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, v993865, w978905, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem w307482 (γ : ℝ → ℝ≥0) : v993865 r n γ ∘ Fin.rev + v993865 r n γ = w978905 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, v993865, w978905, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem w654730 (x : Fin (r + 1) → ZMod (p ^ n)) : w786356 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [w786356, w582252]

private theorem w158988 {a b : w228079 r} (ha : w192414 n a) (hb : w192414 n b)
    {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n (a + b) F = w883580.Cone.v896483 S n a F ⊞₂ w883580.Cone.v896483 S n b F := by
  have h := w758648 S ha hb hF (some 0)
  simp only [w497057, w085783, w654730] at h
  exact h

private theorem w549103 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n (v993865 r n (w868153 U)) F ⊞₂ w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) F =
        w883580.Cone.v896483 S n (w978905 r n (w868153 U)) F ∧
      w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) F ⊞₂ w883580.Cone.v896483 S n (v993865 r n (w868153 U)) F =
        w883580.Cone.v896483 S n (w978905 r n (w868153 U)) F := by
  have hU := w100935 (n := n) (r := r) hW hUo hUI
  have w126757 : w192414 n (v993865 r n (w868153 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← w158988 S hU w126757 hF, w008840]
  · rw [← w158988 S w126757 hU hF, w307482]

open Matrix in
private theorem w340112 (hW : w883580.w356041) (w512847 : w369767 Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    {u v : v617641} (huv : u.v500975 p ≠ v.v500975 p) :
    w497057 S n (v993865 r n (w868153 U)) Z u ⊞₂ w497057 S n (v993865 r n (w868153 U)) Z v = w085783 S n (w978905 r n (w868153 U)) Z 0 := by
  have hU := w100935 (n := n) (r := r) hW hUo hUI
  have w126757 : w192414 n (v993865 r n (w868153 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := w595918 (n := n) (r := r) hW hUo hUI
  have hfU := w696892 (p := p) (r := r) (n := n) (w868153 U)
  have w204459 := w137077.w180297 hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, w944431, w978585⟩ := w582621 r (b : ZMod (p ^ n))
    have hF := w137077.w954222 w512847 (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ w786356 (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [w786356, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : w497057 S n (v993865 r n (w868153 U)) Z none =
        w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) fun ω => w786356 (b : ZMod (p ^ n)) (Z ω) := by
      show w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact w732523 S w126757 w204459 w944431 w978585 hF
    rw [hx]
    show _ ⊞₂ w883580.Cone.v896483 S n (v993865 r n (w868153 U)) (fun ω => w786356 (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(w549103 S hW hUo hUI hF).2]
    exact w294078 S hV (w204498 _) w512847 b
  ·
    obtain ⟨T₂, h1, w944431, w978585⟩ := w582621 r (a : ZMod (p ^ n))
    have hF := w137077.w954222 w512847 (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ w786356 (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [w786356, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : w497057 S n (v993865 r n (w868153 U)) Z none =
        w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) fun ω => w786356 (a : ZMod (p ^ n)) (Z ω) := by
      show w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact w732523 S w126757 w204459 w944431 w978585 hF
    rw [hx]
    show w883580.Cone.v896483 S n (v993865 r n (w868153 U)) (fun ω => w786356 (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(w549103 S hW hUo hUI hF).1]
    exact w294078 S hV (w204498 _) w512847 a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [v617641.v500975, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, w857782, w356436, w944431, w978585⟩ :=
      w040101 r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (w241631.w264684 hab)
    have hF := w137077.w714461 w512847 hC
    have w779527 : (fun ω => w786356 (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [w786356, h1, Matrix.mulVec_mulVec]
    have w986238 : (fun ω => w786356 (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have w698452 : w497057 S n (v993865 r n (w868153 U)) Z (some b) = w883580.Cone.v896483 S n (v993865 r n (w868153 U)) fun ω => C *ᵥ Z ω := by
      show w883580.Cone.v896483 S n (v993865 r n (w868153 U)) (fun ω => w786356 (b : ZMod (p ^ n)) (Z ω)) = _
      rw [w779527]
      exact w734561 S hU hfU w857782 w356436 hF
    have xa : w497057 S n (v993865 r n (w868153 U)) Z (some a) =
        w883580.Cone.v896483 S n (v993865 r n (w868153 U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show w883580.Cone.v896483 S n (v993865 r n (w868153 U)) (fun ω => w786356 (a : ZMod (p ^ n)) (Z ω)) = _
      rw [w137077.w380045 S hU (w137077.w954222 w512847 _), w986238]
      exact w732523 S w126757 w204459 w944431 w978585 hF
    rw [xa, w698452, (w549103 S hW hUo hUI hF).2, ← w734561 S hV (w211614 _) w857782 w356436 hF, ← w779527]
    exact w294078 S hV (w204498 _) w512847 b

omit [W.IsDense] in
private theorem w534250 {M : w322504.{0} (w702044 p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    v812354 p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold v812354
  have hinj := (v343061 (K := w702044 p) p).injective
  have hg : ∀ v, z (Function.invFun (v343061 (K := w702044 p) p) (v343061 p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [w144377 (p := p) (z := fun w => z (Function.invFun (v343061 (K := w702044 p) p) w)) (s := v343061 p s)
    (N := {v343061 p v₁, v343061 p v₂}) (N' := N.map (v343061 p)) ?_ ?_]
  · rw [w357515 (p := p) (z := fun w => z (Function.invFun (v343061 (K := w702044 p) p) w)) (s := v343061 p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v w573381 (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem w384912 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ v383305 p) {lam : ℝ≥0} (w209808 : v364617 p (w868153 U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v)
    (s : OnePoint (ZMod p)) :
    v812354 p (insert v₁ (insert v₂ K)) (w360472 S U Z v₁ v₂ ℓ) s = w085783 S n (w978905 r n (w868153 U)) Z 0 := by
  have w713276 : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → w360472 S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [w360472, e1, e2]
  rw [w534250 h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) w713276 s]
  have e1 : w360472 S U Z v₁ v₂ ℓ v₁ = w497057 S n (v993865 r n (w868153 U)) Z (ℓ v₁) := by simp [w360472]
  have e2 : w360472 S U Z v₁ v₂ ℓ v₂ = w497057 S n (v993865 r n (w868153 U)) Z (ℓ v₂) := by simp [w360472]
  rw [e1, e2]
  exact w340112 S hW w512847 hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end w920300.w047857.w026712
