import P.M62296
import P.M87279
import P.M04426

set_option autoImplicit false
noncomputable section
namespace w837530.w695462
open w056784 w056784.C w810138 w299695 w299695.P w299695.w061498 Matrix Complex Finset
open w056784.C.w216203 hiding w560522 w992543
open w810138.w468798 (w541248 w612121 sym w074208)
open w228282 (w982834 v918804)
open w920401 (w523590 w451596 pull W)
open w399838.v999912 (V)
open scoped ContDiff
variable {g r a : ℕ}

def w965372 (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨v873229 (u (.inl j)), v310244 (u (.inr j)) - 7 / 12⟩
theorem w550474 (u : Fin a ⊕ Fin a → ℝ) : w965372 u ∈ w399838.v999912.w720778 a := fun j => ⟨w269086 _, by
  show _ < v310244 _ - 7 / 12; linarith [w060524 (u (.inr j))]⟩
theorem w054431 {w : V a} (h : w ∈ w399838.v999912.w720778 a) : ∃ u, w965372 u = w := by
  choose x hx using fun j => w138395 (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show v310244 (Real.sinh _) - 7 / 12 = _
  rw [w076744, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem w796019 {u v : Fin a ⊕ Fin a → ℝ} (h : w965372 u = w965372 v) : u = v := funext fun l => by
  rcases l with j | j
  · exact w059722 (congrArg re (congrFun h j))
  · have e : v310244 (u (.inr j)) - 7 / 12 = v310244 (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [w076744, w076744] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem w341480 {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ w176816 J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem w460922 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : w929030 I} (h : w476770 (w176816 I) D f) :
    w476770 (w176816 J) D fun x => f (x ∘ e) := by
  have p := (w920401.A.w356135.1 I (w176816 I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (w176816 I).map (pull e), u ∈ w176816 J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact w341480 (e l)
  exact ⟨w920401.A.v121055 s (p _ h.1), w920401.A.v121055 s (p _ h.2)⟩
theorem w051860 {J : Type} [Fintype J] : ∀ f ∈ w176816 J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (w830144 _).ne').inv fun x => (Real.sqrt_pos.2 (w830144 _)).ne'

def w355409 (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem w186598 {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : w476770 (w176816 J) 3 fun x => w965372 (x ∘ e) j :=
  ⟨w920401.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (w540509 w341480 1 (e (.inl j)))),
    sub_mem (w480350 w341480 (e (.inr j))) (w920401.A.w320738 _)⟩
theorem w768287 (τ : w300491 g) {z : V a} (h : z ∈ w399838.v999912.w720778 a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (w355409 o z)) := by
  have w586492 : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [w355409, abs_mul] using (h j).1.le
    · simpa [w355409, abs_mul] using (h j).1.le
    · simp [w355409]
  · simp
theorem w261536 (z : V a) (j : Fin a) : ex (w355409 (.inl j) z / 2) = w399838.v999912.w221971 z j ∧ ex (w355409 (.inr (.inl j)) z / 2) = (w399838.v999912.w221971 z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (w355409 (.inr (.inr j)) z / 2)).re := by
  rw [w399838.v999912.w615762.w816930, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [w355409, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem w923332 (w664351 : w878967) (w075181 : w230998) (w410163 : w914625) (adj : w243231) (w055909 : w844193) (w104990 : v208488) (ch : w722121) (w620623 : w496632) (nz : w070671) (coe : w264051)
    (w077239 : w875138) (w628094 : w394847) (lim : w719631) {M b R B : ℕ} (w113447 : w299695.w767388 (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (w523590 I)) (Y : (I → ℝ) → w300491 (g + r)) (z : (I → ℝ) → V a) (s : w929030 I),
      Fintype.card I ≤ B ∧ w548221 L 14 B ∧ w399838.v999912.w615762.w053045 L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ w982834 g r ∧ s t ≠ 0) ∧ (∀ p, w623087 R p → ∀ w ∈ w399838.v999912.w720778 a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, w476770 L B fun t => Y t i j) ∧ ∀ k, w476770 L B fun t => s t * w228282.co M (Y t) k := by
  classical
  have hM : w435135 g M := ⟨(w566885 3 (by omega)).trans w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩
  obtain ⟨I₀, _, _, Y, w223984, -, w501625, w822701, w372155, w556408⟩ := ch g r
  have w669257 : 65536 ≤ R := w113447.w641148.mono hb
  have w492462 : 65536 * R ≤ R * R := Nat.mul_le_mul_right R w669257
  have w570428 := (w992543 w113447 hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have w151872 : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := w223984.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (w612121 r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (w612121 r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : w451596 4 (w176816 (I₀ ⊕ Fin a ⊕ Fin a)) := w531058 w341480 fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have w490815 := fun i j => w460922 (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (w822701 i j)
  have w174216 := w186598 (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, w079641, w166225, w293067, w924829, w568345⟩ := gen w664351 w075181 w410163 adj w055909 w104990 w620623 nz w077239 w628094 lim w113447 hb w151872 cN y2 (τ := fun x => v918804 (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => w973183 (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => w788783 (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (w355409 o (w965372 (x ∘ Sum.inr))))
    (fun i j => w490815 _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [w729416 _ 0, w128497 univ fun j => w954601 (w490815 _ _) (w729416 0 (v481252 o j)), w729416 _ 0, w729416 _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [w128497 univ fun i => w936598 (v481252 o i) (w128497 univ fun j => w954601 (w490815 _ _) (w729416 0 (v481252 o j))), w729416 _ 0,
        w927711 (w936598 2 (w174216 j)) (by omega), w729416 _ 0, w927711 (w936598 (-2) (w174216 j)) (by omega), w729416 _ 0,
        w927711 (w936598 I (w255966 (w174216 j).2)) (by omega), w729416 _ 0])
    (fun x => (w372155 _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (w372155 _) (o, c), w768287 _ (w550474 _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, w788783, cond, show v481252 (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => w965372 (x ∘ Sum.inr),
    fun x => (P.w744651 M (w074208 (v918804 (Y (x ∘ Sum.inl)))))⁻¹, by omega, w461929 w166225 hB,
    ⟨w080211 w079641 hB, contDiff_pi.2 fun j => w151705 w051860 (w174216 j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ w550474 _, fun h => ?_⟩,
      fun j => ⟨w927711 (w789916 l1 (w174216 j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(w372155 _).1, show v918804 (Y _) ∈ w499241 g from w809892 (w372155 _).2.1.1 ▸ w555021 w664351 (w293067 x)⟩, inv_ne_zero (w273378 w410163 hM (w293067 x) 0)⟩,
    fun p hp w h => ?_, fun i j => w927711 (w789916 l1 (w490815 i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := w054431 h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (w261536 _ j).1)) (w927711 (w568345 (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (w261536 _ j).2.1)) (w927711 (w568345 (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (w261536 _ j).2.2) (w927711 (w568345 (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (w501625 (congrArg Prod.fst h)) l, congrFun (w796019 (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := w556408 R (hM.1.trans (w113447.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := w054431 h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (w927711 (w954601 (w568345 (.inl k.1)) (w924829 (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (w372155 _).1, Sum.elim_inl, w097175, w544947, Option.elim, one_mul, w973183, w788783, cond]
    ring

end w837530.w695462
