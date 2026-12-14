import Mathlib
import P.M93253

set_option autoImplicit false
noncomputable section
namespace w581521.w243304
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv v261831 w524132 w277309 v159054 w605271)

theorem w208475 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : w274932 P) (hQ : w274932 Q) :
    w274932 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem w851587 {P Q : ∀ p, v921748 p → Prop} (hP : w119390 P) (h : ∀ p v, P p v → Q p v) : w119390 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem w689071 {P Q : ∀ p, v921748 p → Prop} (hP : w119390 P) (hQ : w119390 Q) : w119390 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := w208475 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem w636939 {P Q : ∀ p, v921748 p → Prop} (hP : v783488 P) (hQ : v783488 Q) : v783488 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, w851587 (w689071 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem w066196 {D : w063846} (a b : ℕ) : D.w499190 (a * b) ≤ D.w499190 b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem w984192 {D : w063846} {d e : ℕ} {α : w427199 D.n ℚ} (h : w940399 D D d α) (he : 0 < e) : w940399 D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem w697180 {p : ℕ} {v : v921748 p} {D : w063846} {𝔱 : w508236 D.n} {h : w295602 D.n ℂ} {δ : w427199 D.n ℚ} {m₀ : ℕ}
    (ht : v261831 v 𝔱 (3 * m₀) h δ) : v261831 v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem w685836 {n r j : ℕ} {α : w427199 n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem w820713 : w041547 := by
  intro w467892 w525067 w372676 w892917 w019052 w448662 w333706 w181178 w857084 w077450 w531087 w646464 w659967 w673660 S hS
  intro D 𝔱 T o m x w886819 hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have w561748 : w470272 (S.C D) (o.pr x) 𝔱 := w077450 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ w886819
  have w660735 := w673660 S hS D (o.pr x) 𝔱 w886819 m₀ hm₀
  have w376040 := w646464 S hS D (o.pr x) 𝔱 3 T o m w886819 h0 dvd_rfl hIs
  obtain ⟨r, -, hr, w346755, w612204, w378662⟩ := w448662.2 _ (w636939 w660735.2 w376040) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => w346755 (e.mul_right _)
  have w562043 := w892917 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r w886819 w561748 hr hrM w378662
  have hG := (w019052 D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := w857084 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := w531087 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := w659967 S hS D (o.pr x) 𝔱 3 T o m w886819 h0 dvd_rfl hIs
  have w138681 : w119390 fun p v => ∀ d α y, w940399 D D d α → w605271 v (S.C D) y → w605271 v (S.C D) (v159054 α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have w462405 : w119390 fun p v => m.w300491 v.V x := by
    obtain ⟨N, hN, h⟩ := (w467892 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have w713276 : w119390 fun p (_ : v921748 p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := w636939 w612204 (w636939 w562043 (w636939 hE w378662))
  obtain ⟨N, hN, w264725⟩ := w689071 hR (w689071 w660735.1 (w689071 hG
    (w689071 hL.2.1 (w689071 hK (w689071 w138681 (w689071 w462405 w713276))))))
  refine ⟨r, N, K, hr, w346755, hN, hKf, fun p hp w237598 v => ?_⟩
  obtain ⟨w666257, hunr, ⟨hgd, w071935, -⟩, w667311, hkp, w789970, w167635, hpr⟩ := w264725 p hp w237598 v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := w666257 h1
  have w083031 : w568236 v (o.pr x) 𝔱 δ' := w697180 hS2.w698839
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := w083031.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (w525067 T m v.V p hgd x).1 w167635
  obtain ⟨s, Φ, w816854, -⟩ := hb δ x I τ w083031 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, w816854⟩, ?_⟩⟩
  · intro M' A hM' w691307 w378092
    obtain ⟨A', hA', w980278, -⟩ := w667311 M' 0 hM'
    refine w372676 T m v.V p hgd A A' w980278 (he M' 0 A' hM' hA') (fun g hg => ?_) w691307
    obtain ⟨γ, hγ, w167722⟩ := (hA' g).1 hg
    exact w378092 g γ (w066196 3 M' hγ.1) w167722
  · intro d g hd w119781
    exact (hkp w789970 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g w119781 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := w789970 d _ _ hdk ((w071935 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (w071935 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl w167635⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, w685836 hq⟩
    rw [pow_succ]
    exact w984192 hj hr.pos

end w581521.w243304
