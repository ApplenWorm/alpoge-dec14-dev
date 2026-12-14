import P.M58881
import P.M64273

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.C.w703395
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w399838.K w399838.w060607 w399838.K.P
open w397618 (w534253 w057085 w340002)
open w933418 (v088177 v083616)
open M (w594299 v132643 w758404 w467740 v893965 w273120 w530540)
variable {F : ℕ → ℕ} (g : w265480 F) (r1 : w758404 F) {T : w534253} {m : T.w558391} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem w256299 (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := w349825 g (n := 1) l x
theorem w468010 (h : v893965 ξ) {a : w688233 m n} (e : ∃ x, a.w231743 x) : a.w231743 ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.w618418 m R) (p : w997872 ξ ε) {a : w688233 m n}
include r1 p
theorem w964532 (i : a.w231743 ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (w816339 ℂ ((w601798 g ms.1.1).v836415 k) (w594299 m ξ) (T.ev ξ Φ) → w816339 ℂ ((w601798 g ms.1.1).v836415 (k + 1)) (w594299 m ξ) (ε f)) ∧
      (w816339 ℂ ((w601798 g ms.1.1).v836415 k) (w594299 m ξ) (ε f) → w816339 ℂ ((w601798 g ms.1.1).v836415 (k + 1)) (w594299 m ξ) (T.ev ξ Φ)) := by
  have : w219439 (w601798 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : w219439 (w601798 g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, w467740 m R x → w816339 ℂ ((w601798 g ms.1.1).v836415 k) (w594299 m ξ) (T.ev ξ x) := fun h =>
    w196287 (i := 1) (w504751 (w176501 ms.1 h ξ) (w256299 g 1 (by omega) R))
  have : w219439 (w601798 g ms.1.1) (v811181 ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have o := w628036 p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact w269440 (s := w601798 g ms.1.1) r1 o i' (u (w633628 ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem w833421 (kl : w849801) (w293067 : w176375 F) {D : w063846} {K : w240050.w151962 D} {μ : w018474 K} {ψ : T.F →+* μ.M} {c : w704916.v405338 μ n} (i : a.w231743 ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = v376252 c w b w' b' ∧ w816339 ℂ ((w601798 g ms.1.1).v836415 30) (w594299 m ξ) (ε f))
    {L : Subring T.F} {P : w544874 L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.v364617) (hs : a.v753664 P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.w324956 (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → w816339 ℂ ((w601798 g ms.1.1).v836415 32) (w594299 m ξ) (ε (P.w324956 u e i))) ∧
      (∀ i j k, w816339 ℂ ((w601798 g ms.1.1).v836415 32) (w594299 m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, w816339 ℂ ((w601798 g ms.1.1).v836415 37) (w594299 m ξ) (ε (P.c j i k)) := by
  have : w219439 (w601798 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : w219439 (w601798 g ms.1.1) (v811181 ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have : w219439 (w601798 g ms.1.1) N 0 := ⟨l⟩
  have : w219439 (w601798 g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := v783589.w303121.w601798 g ms.1.1
  obtain ⟨w456038, w475049⟩ := kl D K μ n c N L P _ _ re
  have w166225 := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (w166225 j)
  have y : (of fun i j => γ (w i) (b i) (w166225 i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← w456038]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (w156719 c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → w816339 ℂ ((w601798 g ms.1.1).v836415 32) (w594299 m ξ) (ε (P.w324956 u e i)) := fun u e i h =>
    w333840 (s := w601798 g ms.1.1) r1 (w256299 g 2) (r := fun i => ε (P.w324956 u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.w324956 u e i : T.F) * γ (w i) (b i) (w166225 i) j = γ u e h j := ψ.injective (by
        rw [h1, v376252, ← w474364 re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, w162415 (s := w601798 g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (w475049 b j k)⟩
  rw [Sc.v639272, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact w293067 T m _ (w249396 ms.1 ((w601798 g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem w905714 (fr : w640954) (gb : w850244) (kl : w849801) (no : w273120 F) (en : w530540 F) (w293067 : w176375 F) (w794211 : w190270 F) (w630743 : w098734 F) : w020478 (w733626 F) :=
    fun T D o C m is R s E₀ K μ ψ a c w942729 w296653 w265582 ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := w942729.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := w794211.2 T D o C m is R s E₀ K μ ψ a c w942729 w296653 w265582 ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((w601798 g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, w902116⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := v424036 w902116
  have i := w468010 w902116 ex
  have r := hr ξ i
  have up := fun k => w249396 ms.1 ((w601798 g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = v376252 c w b w' b' ∧ w816339 ℂ ((w601798 g ms.1.1).v836415 30) (w594299 m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := w630743 T D o C m is R s E₀ K μ ψ a c w942729 w296653 w265582 ex hc hr w b w' b' h h'
      exact ⟨f, h, (w964532 g r1 ms p i he q).1 (w196287 (i := 2) (w504751 (w176501 (up 1) sp ξ) (w256299 g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (w140278 T m.Γ ξ) w265582 hc hr i (fun _ => Iff.rfl) s E₀ w296653
  have cs := (w833421 g r1 ms p kl w293067 i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have w161593 := fun f => (w265582.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, w320304⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.tow681938 w296653 K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => w161593 f
  obtain ⟨⟨c₀, w136914⟩, ⟨𝒟, w399631⟩, -⟩ := sh.inv
  replace w136914 := fun g => (w136914 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), w445168 μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨w616247 r _ _ _, rfl⟩
  have w568829 : w445168 μ (o.pr ξ) (w825663 D.L μ.M)⁻¹ (w825663 D.L ℂ)⁻¹ := by
    rw [show w825663 D.L μ.M = (w825663 D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, w769529]
    exact .const r.1 _
  have w368920 : w445168 μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := w909565 r.1 (((w445168.const r.1 E₀).mul r.1 w568829).mul r.1 w368920) Q e
  have e2 := ((ev w₀ b₀).mul r.1 w568829).mul r.1 w368920
  rw [← hf, (w161593 f).2, ← w092143, ← ((w136914 k).1 mk).2 Q hQ, ← w759329, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w320304, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : w219439 (w601798 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : w219439 (w601798 g ms.1.1) (v811181 ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have : w219439 (w601798 g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : w812906 (w601798 g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : w219439 (w601798 g ms.1.1) e' 1 := ⟨he⟩
  have : w219439 (w601798 g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : w219439 (w601798 g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := v783589.w303121.w601798 g ms.1.1
  have z := val (s := w601798 g ms.1.1) (a := w594299 m ξ) r1 (w256299 g 2) (sh.sz.2.2.2.2 Q hQ) (v224196 ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := w399631 h (sh.w739279.1 ▸ u)
    exact ⟨δ, d, k, ((w136914 k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => w196287 (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((w161593 f).2.symm.trans (congrArg _ (h.trans (w156719 c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ w196287 t) e
  rw [← e1] at z
  have w617143 := (en T m _ (up 63) Φ).1 ξ w902116 ((w964532 g r1 ms p i he q).2 z)
  have w020316 := ((en T m _ (up 64) Φ).2 (by rw [Sc.v639272]; exact w617143)).2.2.1 _ (o097893 _ _ _) dg fx
  exact w336246 w020316 (((w601798 g ms.1.1).v639272 64).ge.trans ((w601798 g ms.1.1).up (j := 99)))
end w399838.C.w703395
