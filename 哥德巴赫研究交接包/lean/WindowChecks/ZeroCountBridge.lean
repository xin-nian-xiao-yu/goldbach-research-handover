import WindowChecks.ZeroWindows
import Conjectures.Goldbach.GmDirichletZeroCount

namespace ZeroCountBridge
open scoped Classical
abbrev Copy := (Σ _ : ℂ, ℕ)
def ordinate (i : Copy) := i.1.im
def valid (f : ℂ → ℂ) (i : Copy) : Prop :=
  0 < i.1.re ∧ i.1.re < 1 ∧ f i.1 = 0 ∧ i.2 < analyticOrderNatAt f i.1
noncomputable def mainTerm (q u : ℝ) := u/Real.pi * Real.log (q*u/(2*Real.pi*Real.exp 1))
noncomputable def err (q u : ℝ) := 0.35*Real.log (q*u)+6.5
noncomputable def scale (q T : ℝ) := 1 + Real.log (q*(T+10))

-- A finite set indexes copies, not just distinct ordinates.
def Count (f : ℂ → ℂ) (q : ℝ) : Prop :=
  ∀ u : ℝ, 2 ≤ u → ∃ Z : Finset Copy,
    (∀ i, i ∈ Z ↔ valid f i ∧ |ordinate i| ≤ u) ∧
    |(Z.card:ℝ) - mainTerm q u| ≤ err q u

private theorem scale_one {q T : ℝ} (hq : 1 ≤ q) (hT : 0 ≤ T) : 1 ≤ scale q T := by
  unfold scale
  linarith [Real.log_nonneg (show 1 ≤ q*(T+10) by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ T+10 by linarith)])]

private theorem log_le_scale {q T u : ℝ} (hq : 1 ≤ q) (hu : 0 < u) (hh : u ≤ T+10) :
    Real.log (q*u) ≤ scale q T := by
  have hp : 0 < q := by linarith
  have := Real.log_le_log (mul_pos hp hu) (mul_le_mul_of_nonneg_left hh hp.le)
  unfold scale
  linarith

private theorem upper_log (q u : ℝ) (hp : 0 < q*u) :
    Real.log (q*u/(2*Real.pi*Real.exp 1)) ≤ Real.log (q*u) := by
  apply Real.log_le_log (by positivity)
  apply div_le_self hp.le
  nlinarith [Real.pi_gt_three, Real.add_one_le_exp (1:ℝ),
    mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three])
      (show 0 ≤ Real.exp 1-1 by linarith [Real.add_one_le_exp (1:ℝ)])]

private theorem main_diff {q l u T : ℝ} (hq : 1 ≤ q) (hl : 2 ≤ l)
    (hlu : l ≤ u) (hd : u-l ≤ 4) (ht : u ≤ T+10) (hT : 0 ≤ T) :
    mainTerm q u - mainTerm q l ≤ 4*scale q T + 4 := by
  have lp : 0 < l := by linarith
  have up : 0 < u := by linarith
  have qp : 0 < q := by linarith
  let d := 2*Real.pi*Real.exp 1
  have dp : 0 < d := by dsimp [d]; positivity
  have logid : Real.log (q*u/d) - Real.log (q*l/d) = Real.log (u/l) := by
    rw [Real.log_div (mul_pos qp up).ne' dp.ne', Real.log_div (mul_pos qp lp).ne' dp.ne',
      Real.log_mul qp.ne' up.ne', Real.log_mul qp.ne' lp.ne', Real.log_div up.ne' lp.ne']; ring
  have ratio := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos up lp)) lp.le
  have cancel : l*(u/l-1) = u-l := by field_simp
  rw [cancel] at ratio
  have hi := (upper_log q u (mul_pos qp up)).trans (log_le_scale hq up ht)
  have h := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlu)
  have h' := mul_le_mul_of_nonneg_right hd (show 0 ≤ scale q T by linarith [scale_one hq hT])
  change u/Real.pi*Real.log (q*u/d) - l/Real.pi*Real.log (q*l/d) ≤ _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  apply (div_le_iff₀ Real.pi_pos).mpr
  change (u-l)*Real.log (q*u/d) ≤ _ at h
  have hc := mul_le_mul_of_nonneg_left (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    (show 0 ≤ 4*scale q T+4 by linarith [scale_one hq hT])
  rw [← logid] at ratio
  nlinarith only [ratio,h,h',hd,hc]

private theorem total {q T u : ℝ} {f : ℂ → ℂ} (cnt : Count f q) (hq : 1 ≤ q)
    (hT : 0 ≤ T) (hu : 2 ≤ u) (ht : u ≤ T+10) (G : Finset Copy)
    (hg : ∀ i ∈ G, valid f i ∧ |ordinate i| ≤ u) :
    (G.card:ℝ) ≤ (u+8)*scale q T := by
  obtain ⟨Z,hZ,herr⟩ := cnt u hu
  have hc : (G.card:ℝ) ≤ Z.card := by
    exact_mod_cast Finset.card_le_card (fun i hi => (hZ i).2 (hg i hi))
  have hs := scale_one hq hT
  have hu' : 0 < u := by linarith
  have hlog := log_le_scale hq hu' ht
  have hh := (upper_log q u (mul_pos (by linarith) hu')).trans hlog
  have hp : u/Real.pi ≤ u := div_le_self hu'.le (by linarith [Real.pi_gt_three])
  have hm := (mul_le_mul_of_nonneg_left hh (show 0 ≤ u/Real.pi by positivity)).trans
    (mul_le_mul_of_nonneg_right hp (by linarith))
  have he := (abs_le.mp herr).2
  unfold mainTerm err at he
  nlinarith only [hc,he,hm,hlog,hs]

-- A padded lower cutoff makes this valid for closed boxes, including zeros
-- exactly at the lower endpoint. Signed heights need no symmetry of χ.
theorem unitBox {q T a : ℝ} {f : ℂ → ℂ} (cnt : Count f q) (hq : 1 ≤ q)
    (hT : 0 ≤ T) (G : Finset Copy) (hg : ∀ i ∈ G, valid f i ∧ |ordinate i| ≤ T)
    (box : ∀ i ∈ G, a ≤ ordinate i ∧ ordinate i ≤ a+1) :
    (G.card:ℝ) ≤ 24*scale q T := by
  have hs := scale_one hq hT
  by_cases hn : G.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp; linarith
  obtain ⟨j,hj⟩ := hn
  have hab (i) (hi : i ∈ G) : abs (|a| - |ordinate i|) ≤ 1 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr (by
      obtain ⟨h1,h2⟩ := box i hi
      constructor <;> linarith))
  have haT : |a| ≤ T+1 := by linarith [(abs_le.mp (hab j hj)).2,(hg j hj).2]
  by_cases ha : |a| < 4
  · have hh := total cnt hq hT (u := 6) (by norm_num) (by linarith) G (fun i hi =>
      ⟨(hg i hi).1, by linarith [(abs_le.mp (hab i hi)).1]⟩)
    linarith
  obtain ⟨L,hL,eL⟩ := cnt (|a|-2) (by linarith)
  obtain ⟨U,hU,eU⟩ := cnt (|a|+2) (by linarith)
  have dis : Disjoint G L := Finset.disjoint_left.mpr (by
    intro i hi hli
    linarith [((hL i).1 hli).2,(abs_le.mp (hab i hi)).2])
  have sub : G ∪ L ⊆ U := by
    intro i hi
    apply (hU i).2
    rcases Finset.mem_union.mp hi with h | h
    · exact ⟨(hg i h).1, by linarith [(abs_le.mp (hab i h)).1]⟩
    · exact ⟨((hL i).1 h).1, by linarith [((hL i).1 h).2]⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hc
  have hc' : (G.card:ℝ)+L.card ≤ U.card := by exact_mod_cast hc
  have hmain := main_diff (q := q) (l := |a|-2) (u := |a|+2) hq (by linarith)
    (by linarith) (by linarith) (by linarith : |a|+2 ≤ T+10) hT
  have el := (abs_le.mp eL).1
  have eu := (abs_le.mp eU).2
  unfold err at el eu
  linarith [log_le_scale hq (by linarith : 0 < |a|-2) (by linarith : |a|-2 ≤ T+10),
    log_le_scale hq (by linarith : 0 < |a|+2) (by linarith : |a|+2 ≤ T+10)]

theorem kernel {q T : ℝ} {f : ℂ → ℂ} (cnt : Count f q) (hq : 1 ≤ q)
    (hT : 2 ≤ T) (G : Finset Copy) (hg : ∀ i ∈ G, valid f i ∧ |ordinate i| ≤ T)
    (c : Copy → ℝ) (hc : ∀ i ∈ G, |c i| ≤ 1) :
    ∑ i ∈ G, ∑ j ∈ G, |c i*c j|/(1+|ordinate i-ordinate j|^2) ≤
      1200*T*(scale q T)^2 := by
  have hs := scale_one hq (show 0 ≤ T by linarith)
  have hu : ZeroWindows.UnitCount G ordinate (24*scale q T) := by
    intro a
    apply unitBox cnt hq (by linarith)
    · intro i hi; exact hg i (Finset.mem_filter.mp hi).1
    · intro i hi; exact (Finset.mem_filter.mp hi).2
  have ht := total cnt hq (by linarith : 0 ≤ T) hT (by linarith) G hg
  have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ 10*(24*scale q T) by linarith)
  have hh := ZeroWindows.kernel_sum_bound G ordinate c _ hu hc
  exact hh.trans (hmul.trans (by nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) (sq_nonneg (scale q T))]))

theorem primitiveCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    Count χ.LFunction q := by
  intro u hu
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.GmDirichletZeroCount q χ hp u hu
  refine ⟨Z.sigma (fun z => Finset.range (analyticOrderNatAt χ.LFunction z)), ?_, ?_⟩
  · intro i
    simp only [Finset.mem_sigma, Finset.mem_range, hZ, valid, ordinate]
    tauto
  · simpa only [Finset.card_sigma, Finset.card_range, mainTerm, err] using he

theorem primitiveKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {T : ℝ} (hT : 2 ≤ T) (G : Finset Copy)
    (hg : ∀ i ∈ G, valid χ.LFunction i ∧ |ordinate i| ≤ T)
    (c : Copy → ℝ) (hc : ∀ i ∈ G, |c i| ≤ 1) :
    ∑ i ∈ G, ∑ j ∈ G, |c i*c j|/(1+|ordinate i-ordinate j|^2) ≤
      1200*T*(scale q T)^2 :=
  kernel (primitiveCount χ hp) (by exact_mod_cast (NeZero.one_le : 1 ≤ q)) hT G hg c hc
theorem primitiveUnitBox {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (t : ℝ) (G : Finset Copy)
    (hg : ∀ i ∈ G, valid χ.LFunction i ∧ t-1 ≤ ordinate i ∧ ordinate i ≤ t) :
    (G.card:ℝ) ≤ 24*scale q (|t|+1) := by
  apply unitBox (a := t-1) (primitiveCount χ hp)
    (by exact_mod_cast (NeZero.one_le : 1 ≤ q)) (by positivity)
  · intro i hi
    obtain ⟨hv,hl,hr⟩ := hg i hi
    exact ⟨hv, abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩
  · intro i hi
    obtain ⟨_,hl,hr⟩ := hg i hi
    exact ⟨hl, by linarith⟩
end ZeroCountBridge
