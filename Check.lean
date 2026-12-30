import Jacobian
import Safety
import Robust
import AdaptiveExample
import Hjb
import Handoff
import HjbRegion
import Relearn
import Picture
import Sampled
import Learning

/-! # 公理の確認（`sorry` があれば `sorryAx` が出る） -/

#print axioms Control.lyapunov_direct
#print axioms Control.linear_stable
#print axioms Control.lyapunov_indirect
#print axioms Control.lqr_optimal
#print axioms Control.lqr_optimal_eq
#print axioms Control.kalman_completion
#print axioms Control.observerLoop_eq
#print axioms Control.separation_charpoly
#print axioms Control.separation_lyapunov
#print axioms Control.obsv_eq_ctrb_transpose
#print axioms Control.pbh_of_ctrb
#print axioms Control.lqr_gain_margin
#print axioms Pendulum.controllable
#print axioms Pendulum.observable_from_cart
#print axioms Pendulum.angles_blind_to_cart
#print axioms Pendulum.lqr_cert
#print axioms Pendulum.observer_cert
#print axioms Pendulum.lqr_linear_stable
#print axioms Pendulum.lqg_linear_stable
#print axioms Pendulum.motor_gain_robust
#print axioms Pendulum.cart_stays_in_half_meter
#print axioms Pendulum.plant_eom
#print axioms Pendulum.plant_hasFDerivAt
#print axioms Pendulum.lqr_nonlinear_stable
#print axioms Pendulum.lqr_nonlinear_stays_near
#print axioms Pendulum.lqg_nonlinear_stable

/-! ## 質量とモータの力に誤差がある場合 -/

#print axioms Adaptive.eom_iff_ratios
#print axioms Adaptive.eom_scale
#print axioms Adaptive.ratios_mem_box
#print axioms Adaptive.separation
#print axioms Adaptive.true_mem_ident
#print axioms Adaptive.robust_contract
#print axioms Adaptive.always_safe
#print axioms Adaptive.term_valid
#print axioms Adaptive.Supervised.safe
#print axioms Adaptive.Supervised.upright
#print axioms Adaptive.plan0_valid
#print axioms Adaptive.uncertain_pendulum
#print axioms Adaptive.within_budget
#print axioms Adaptive.actual_force_le
#print axioms Adaptive.uncertain_pendulum_upright

/-! ## 振り上げと、受け止める範囲 -/

#print axioms Control.hjb_lower
#print axioms Control.hjb_attained
#print axioms Control.hjb_optimal
#print axioms Control.lqr_hjb
#print axioms Pendulum.den_pos
#print axioms Pendulum.swingup_work
#print axioms Pendulum.swingup_travel
#print axioms Pendulum.Region.core
#print axioms Control.lyapunov_region
#print axioms Pendulum.catch_region
#print axioms Pendulum.catch_upright
#print axioms Pendulum.same_tilt_mem
#print axioms Pendulum.any_tilt_mem
#print axioms Pendulum.safe_handoff
#print axioms Pendulum.handoff_by_estimate

/-! ## HJB の 1 本の制御則（線形化しない） -/

#print axioms Control.hjbInput_min
#print axioms Control.hjb_lyapunov
#print axioms Control.hjb_cost_le
#print axioms Pendulum.HjbCert.core
#print axioms Pendulum.plant_affine
#print axioms Pendulum.hjb_decrease
#print axioms Pendulum.hjb_exact
#print axioms Pendulum.hjb_upright
#print axioms Pendulum.hjb_upright_cost
#print axioms Pendulum.hjb_reach
#print axioms Pendulum.hjb_same_tilt
#print axioms Pendulum.hjb_any_tilt
#print axioms Pendulum.passes_uh
#print axioms Pendulum.passes_upright
#print axioms Pendulum.passes_reach

/-! ## ヒンジに抵抗が加わった振子と、学び直し -/

#print axioms Damper.eom_iff_ratios
#print axioms Damper.before_is_plant
#print axioms Damper.swingup_work
#print axioms Damper.lost_nonneg
#print axioms Damper.eom_existsUnique
#print axioms Damper.oldPasses_before
#print axioms Damper.bad_increase
#print axioms Damper.old_check_fails
#print axioms Damper.no_old_law
#print axioms Damper.after_cand
#print axioms Damper.Cert.core
#print axioms Damper.passes_wn
#print axioms Damper.new_upright
#print axioms Damper.new_same_tilt
#print axioms Damper.new_any_tilt
#print axioms Damper.balance_cart
#print axioms Damper.balance_lower
#print axioms Damper.balance_upper
#print axioms Damper.balances_linear
#print axioms Damper.Row.true_kept
#print axioms Damper.remaining_antitone
#print axioms Damper.safe_relearn
#print axioms Damper.exists_law

/-! ## 1 枚の画像だけでは立てられない -/

#print axioms Control.no_approach
#print axioms Pendulum.onePictureLoop_reversible
#print axioms Pendulum.one_picture_never_approaches
#print axioms Control.det_trace_le
#print axioms Pendulum.step_reverse
#print axioms Pendulum.det_Ah
#print axioms Pendulum.trace_Ah
#print axioms Pendulum.one_picture_sampled_grows

/-! ## 失敗から学ぶループは、有限回の失敗で終わる -/

#print axioms Learning.truth_kept
#print axioms Learning.cand_nonempty
#print axioms Learning.failure_removes_ball
#print axioms Learning.failures_separated
#print axioms Learning.failures_bounded
#print axioms Learning.failures_le_boxes
#print axioms Learning.exists_success
#print axioms Learning.estimate_error
#print axioms Learning.checked_mem
